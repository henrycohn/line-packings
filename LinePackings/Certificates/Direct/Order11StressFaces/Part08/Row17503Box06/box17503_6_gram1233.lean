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
private def box17503_6_gram1233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1213_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_6_gram1233_run0 : Option (Grid 11) := box17503_6_gram1233_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1233_run0_eq : (box17503_6_gram1213_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_6_gram1233_run0 := by decide +kernel

private theorem box17503_6_gram1233_run : box17503_6_gram1213_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_6_gram1233_run0 :=
  box17503_6_gram1233_run0_eq

private def box17503_6_gram1233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1233_run0 0 0 8 10 (-19150761106381) false).map Grid.toRows)
private def box17503_6_gram1233_left : Option (Grid 11) := box17503_6_gram1233_leftRows.map Grid.ofRows
private theorem box17503_6_gram1233_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1233_run0 0 0 8 10 (-19150761106381) false = box17503_6_gram1233_left := by decide +kernel

private def box17503_6_gram1233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1233_run0 0 0 8 10 (-19150761106381) true).map Grid.toRows)
private def box17503_6_gram1233_right : Option (Grid 11) := box17503_6_gram1233_rightRows.map Grid.ofRows
private theorem box17503_6_gram1233_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1233_run0 0 0 8 10 (-19150761106381) true = box17503_6_gram1233_right := by decide +kernel

private theorem box17503_6_gram1234_run : box17503_6_gram1233_left.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram1233_left :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram1233_left

private def box17503_6_gram1234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1233_left 0 0 1 8 (123295766157314) false).map Grid.toRows)
private def box17503_6_gram1234_left : Option (Grid 11) := box17503_6_gram1234_leftRows.map Grid.ofRows
private theorem box17503_6_gram1234_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1233_left 0 0 1 8 (123295766157314) false = box17503_6_gram1234_left := by decide +kernel

private def box17503_6_gram1234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1233_left 0 0 1 8 (123295766157314) true).map Grid.toRows)
private def box17503_6_gram1234_right : Option (Grid 11) := box17503_6_gram1234_rightRows.map Grid.ofRows
private theorem box17503_6_gram1234_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1233_left 0 0 1 8 (123295766157314) true = box17503_6_gram1234_right := by decide +kernel

private def box17503_6_gram1235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1234_left.bind (run row17503Orientation.signs 8 0x923132404298918450a29231403184a042a021a032804310a28582a0a2859381438182a0a285918490844081904184a082a0918484a140a1a0818031))).map Grid.toRows)
private def box17503_6_gram1235_run0 : Option (Grid 11) := box17503_6_gram1235_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1235_run0_eq : (box17503_6_gram1234_left.bind (run row17503Orientation.signs 8 0x923132404298918450a29231403184a042a021a032804310a28582a0a2859381438182a0a285918490844081904184a082a0918484a140a1a0818031)) = box17503_6_gram1235_run0 := by decide +kernel

private def box17503_6_gram1235_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1235_run0.bind (run row17503Orientation.signs 8 0x923132404298918450a29231403184a042a021a032804310a28582a0a2859381438182a0a285918490844081))).map Grid.toRows)
private def box17503_6_gram1235_run8 : Option (Grid 11) := box17503_6_gram1235_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1235_run8_eq : (box17503_6_gram1235_run0.bind (run row17503Orientation.signs 8 0x923132404298918450a29231403184a042a021a032804310a28582a0a2859381438182a0a285918490844081)) = box17503_6_gram1235_run8 := by decide +kernel

private def box17503_6_gram1235_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1235_run8.bind (run row17503Orientation.signs 8 0x923132404298918450a29231403184a042a021a032804310a28582a0))).map Grid.toRows)
private def box17503_6_gram1235_run16 : Option (Grid 11) := box17503_6_gram1235_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1235_run16_eq : (box17503_6_gram1235_run8.bind (run row17503Orientation.signs 8 0x923132404298918450a29231403184a042a021a032804310a28582a0)) = box17503_6_gram1235_run16 := by decide +kernel

private def box17503_6_gram1235_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1235_run16.bind (run row17503Orientation.signs 6 0x923132404298918450a29231))).map Grid.toRows)
private def box17503_6_gram1235_run24 : Option (Grid 11) := box17503_6_gram1235_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1235_run24_eq : (box17503_6_gram1235_run16.bind (run row17503Orientation.signs 6 0x923132404298918450a29231)) = box17503_6_gram1235_run24 := by decide +kernel

private theorem box17503_6_gram1235_run : box17503_6_gram1234_left.bind (run row17503Orientation.signs 30 0x923132404298918450a29231403184a042a021a032804310a28582a0a2859381438182a0a285918490844081904184a082a0918484a140a1a0818031) = box17503_6_gram1235_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x923132404298918450a29231403184a042a021a032804310a28582a0a2859381438182a0a285918490844081904184a082a0918484a140a1a0818031 box17503_6_gram1235_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x923132404298918450a29231403184a042a021a032804310a28582a0a2859381438182a0a285918490844081 box17503_6_gram1235_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x923132404298918450a29231403184a042a021a032804310a28582a0 box17503_6_gram1235_run16_eq (box17503_6_gram1235_run24_eq)))

private def box17503_6_gram1235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1235_run24 0 0 1 10 (184507073086180) false).map Grid.toRows)
private def box17503_6_gram1235_left : Option (Grid 11) := box17503_6_gram1235_leftRows.map Grid.ofRows
private theorem box17503_6_gram1235_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1235_run24 0 0 1 10 (184507073086180) false = box17503_6_gram1235_left := by decide +kernel

private def box17503_6_gram1235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1235_run24 0 0 1 10 (184507073086180) true).map Grid.toRows)
private def box17503_6_gram1235_right : Option (Grid 11) := box17503_6_gram1235_rightRows.map Grid.ofRows
private theorem box17503_6_gram1235_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1235_run24 0 0 1 10 (184507073086180) true = box17503_6_gram1235_right := by decide +kernel

private def box17503_6_gram1236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1235_left.bind (run row17503Orientation.signs 8 0x409880949052923184a021a095803240431050a84298918484a140a19381a0819081))).map Grid.toRows)
private def box17503_6_gram1236_run0 : Option (Grid 11) := box17503_6_gram1236_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1236_run0_eq : (box17503_6_gram1235_left.bind (run row17503Orientation.signs 8 0x409880949052923184a021a095803240431050a84298918484a140a19381a0819081)) = box17503_6_gram1236_run0 := by decide +kernel

private def box17503_6_gram1236_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1236_run0.bind (run row17503Orientation.signs 8 0x409880949052923184a021a0958032404310))).map Grid.toRows)
private def box17503_6_gram1236_run8 : Option (Grid 11) := box17503_6_gram1236_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1236_run8_eq : (box17503_6_gram1236_run0.bind (run row17503Orientation.signs 8 0x409880949052923184a021a0958032404310)) = box17503_6_gram1236_run8 := by decide +kernel

private def box17503_6_gram1236_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1236_run8.bind (run row17503Orientation.signs 1 0x4098))).map Grid.toRows)
private def box17503_6_gram1236_run16 : Option (Grid 11) := box17503_6_gram1236_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1236_run16_eq : (box17503_6_gram1236_run8.bind (run row17503Orientation.signs 1 0x4098)) = box17503_6_gram1236_run16 := by decide +kernel

private theorem box17503_6_gram1236_run : box17503_6_gram1235_left.bind (run row17503Orientation.signs 17 0x409880949052923184a021a095803240431050a84298918484a140a19381a0819081) = box17503_6_gram1236_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x409880949052923184a021a095803240431050a84298918484a140a19381a0819081 box17503_6_gram1236_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x409880949052923184a021a0958032404310 box17503_6_gram1236_run8_eq (box17503_6_gram1236_run16_eq))

def box17503_6_gram1236 : Tree 11 := .close 17 0x409880949052923184a021a095803240431050a84298918484a140a19381a0819081
private theorem box17503_6_gram1236_checked : box17503_6_gram1236.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1235_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1236_run (by decide +kernel)

private def box17503_6_gram1237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1235_right.bind (run row17503Orientation.signs 8 0x809490529580924395829081923182a042a021a03240431050a840a1a041))).map Grid.toRows)
private def box17503_6_gram1237_run0 : Option (Grid 11) := box17503_6_gram1237_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1237_run0_eq : (box17503_6_gram1235_right.bind (run row17503Orientation.signs 8 0x809490529580924395829081923182a042a021a03240431050a840a1a041)) = box17503_6_gram1237_run0 := by decide +kernel

private def box17503_6_gram1237_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1237_run0.bind (run row17503Orientation.signs 7 0x8094905295809243958290819231))).map Grid.toRows)
private def box17503_6_gram1237_run8 : Option (Grid 11) := box17503_6_gram1237_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1237_run8_eq : (box17503_6_gram1237_run0.bind (run row17503Orientation.signs 7 0x8094905295809243958290819231)) = box17503_6_gram1237_run8 := by decide +kernel

private theorem box17503_6_gram1237_run : box17503_6_gram1235_right.bind (run row17503Orientation.signs 15 0x809490529580924395829081923182a042a021a03240431050a840a1a041) = box17503_6_gram1237_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x809490529580924395829081923182a042a021a03240431050a840a1a041 box17503_6_gram1237_run0_eq (box17503_6_gram1237_run8_eq)

def box17503_6_gram1237 : Tree 11 := .close 15 0x809490529580924395829081923182a042a021a03240431050a840a1a041
private theorem box17503_6_gram1237_checked : box17503_6_gram1237.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1235_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1237_run (by decide +kernel)

def box17503_6_gram1235 : Tree 11 := .split 30 0x923132404298918450a29231403184a042a021a032804310a28582a0a2859381438182a0a285918490844081904184a082a0918484a140a1a0818031 1 10 (184507073086180) box17503_6_gram1236 box17503_6_gram1237
private theorem box17503_6_gram1235_checked : box17503_6_gram1235.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1234_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1235_run box17503_6_gram1235_left_eq box17503_6_gram1235_right_eq box17503_6_gram1236_checked box17503_6_gram1237_checked

private def box17503_6_gram1238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1234_right.bind (run row17503Orientation.signs 2 0x51a48031))).map Grid.toRows)
private def box17503_6_gram1238_run0 : Option (Grid 11) := box17503_6_gram1238_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1238_run0_eq : (box17503_6_gram1234_right.bind (run row17503Orientation.signs 2 0x51a48031)) = box17503_6_gram1238_run0 := by decide +kernel

private theorem box17503_6_gram1238_run : box17503_6_gram1234_right.bind (run row17503Orientation.signs 2 0x51a48031) = box17503_6_gram1238_run0 :=
  box17503_6_gram1238_run0_eq

private def box17503_6_gram1238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1238_run0 0 0 1 10 (184507073086180) false).map Grid.toRows)
private def box17503_6_gram1238_left : Option (Grid 11) := box17503_6_gram1238_leftRows.map Grid.ofRows
private theorem box17503_6_gram1238_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1238_run0 0 0 1 10 (184507073086180) false = box17503_6_gram1238_left := by decide +kernel

private def box17503_6_gram1238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1238_run0 0 0 1 10 (184507073086180) true).map Grid.toRows)
private def box17503_6_gram1238_right : Option (Grid 11) := box17503_6_gram1238_rightRows.map Grid.ofRows
private theorem box17503_6_gram1238_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1238_run0 0 0 1 10 (184507073086180) true = box17503_6_gram1238_right := by decide +kernel

private def box17503_6_gram1239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1238_left.bind (run row17503Orientation.signs 8 0x904151a450a4918484a154a140a1a081))).map Grid.toRows)
private def box17503_6_gram1239_run0 : Option (Grid 11) := box17503_6_gram1239_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1239_run0_eq : (box17503_6_gram1238_left.bind (run row17503Orientation.signs 8 0x904151a450a4918484a154a140a1a081)) = box17503_6_gram1239_run0 := by decide +kernel

private theorem box17503_6_gram1239_run : box17503_6_gram1238_left.bind (run row17503Orientation.signs 8 0x904151a450a4918484a154a140a1a081) = box17503_6_gram1239_run0 :=
  box17503_6_gram1239_run0_eq

private def box17503_6_gram1239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1239_run0 0 0 8 10 (-31870477412520) false).map Grid.toRows)
private def box17503_6_gram1239_left : Option (Grid 11) := box17503_6_gram1239_leftRows.map Grid.ofRows
private theorem box17503_6_gram1239_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1239_run0 0 0 8 10 (-31870477412520) false = box17503_6_gram1239_left := by decide +kernel

private def box17503_6_gram1239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1239_run0 0 0 8 10 (-31870477412520) true).map Grid.toRows)
private def box17503_6_gram1239_right : Option (Grid 11) := box17503_6_gram1239_rightRows.map Grid.ofRows
private theorem box17503_6_gram1239_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1239_run0 0 0 8 10 (-31870477412520) true = box17503_6_gram1239_right := by decide +kernel

private def box17503_6_gram1240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1239_left.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_6_gram1240_run0 : Option (Grid 11) := box17503_6_gram1240_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1240_run0_eq : (box17503_6_gram1239_left.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a28582a0)) = box17503_6_gram1240_run0 := by decide +kernel

private theorem box17503_6_gram1240_run : box17503_6_gram1239_left.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a28582a0) = box17503_6_gram1240_run0 :=
  box17503_6_gram1240_run0_eq

private def box17503_6_gram1240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1240_run0 0 0 1 8 (135617603363148) false).map Grid.toRows)
private def box17503_6_gram1240_left : Option (Grid 11) := box17503_6_gram1240_leftRows.map Grid.ofRows
private theorem box17503_6_gram1240_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1240_run0 0 0 1 8 (135617603363148) false = box17503_6_gram1240_left := by decide +kernel

private def box17503_6_gram1240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1240_run0 0 0 1 8 (135617603363148) true).map Grid.toRows)
private def box17503_6_gram1240_right : Option (Grid 11) := box17503_6_gram1240_rightRows.map Grid.ofRows
private theorem box17503_6_gram1240_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1240_run0 0 0 1 8 (135617603363148) true = box17503_6_gram1240_right := by decide +kernel

private def box17503_6_gram1241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1240_left.bind (run row17503Orientation.signs 8 0x328082a932a993a892a8a298a28592a3a943a9819381438182a032a0918484a1a381a0818031))).map Grid.toRows)
private def box17503_6_gram1241_run0 : Option (Grid 11) := box17503_6_gram1241_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1241_run0_eq : (box17503_6_gram1240_left.bind (run row17503Orientation.signs 8 0x328082a932a993a892a8a298a28592a3a943a9819381438182a032a0918484a1a381a0818031)) = box17503_6_gram1241_run0 := by decide +kernel

private def box17503_6_gram1241_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1241_run0.bind (run row17503Orientation.signs 8 0x328082a932a993a892a8a298a28592a3a943a9819381))).map Grid.toRows)
private def box17503_6_gram1241_run8 : Option (Grid 11) := box17503_6_gram1241_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1241_run8_eq : (box17503_6_gram1241_run0.bind (run row17503Orientation.signs 8 0x328082a932a993a892a8a298a28592a3a943a9819381)) = box17503_6_gram1241_run8 := by decide +kernel

private def box17503_6_gram1241_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1241_run8.bind (run row17503Orientation.signs 3 0x328082a932a9))).map Grid.toRows)
private def box17503_6_gram1241_run16 : Option (Grid 11) := box17503_6_gram1241_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1241_run16_eq : (box17503_6_gram1241_run8.bind (run row17503Orientation.signs 3 0x328082a932a9)) = box17503_6_gram1241_run16 := by decide +kernel

private theorem box17503_6_gram1241_run : box17503_6_gram1240_left.bind (run row17503Orientation.signs 19 0x328082a932a993a892a8a298a28592a3a943a9819381438182a032a0918484a1a381a0818031) = box17503_6_gram1241_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x328082a932a993a892a8a298a28592a3a943a9819381438182a032a0918484a1a381a0818031 box17503_6_gram1241_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x328082a932a993a892a8a298a28592a3a943a9819381 box17503_6_gram1241_run8_eq (box17503_6_gram1241_run16_eq))

def box17503_6_gram1241 : Tree 11 := .close 19 0x328082a932a993a892a8a298a28592a3a943a9819381438182a032a0918484a1a381a0818031
private theorem box17503_6_gram1241_checked : box17503_6_gram1241.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1240_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1241_run (by decide +kernel)

private def box17503_6_gram1242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1240_right.bind (run row17503Orientation.signs 8 0x8094905292a89285a943954354a1a9819381438153a851a850a884a1a381a0818031))).map Grid.toRows)
private def box17503_6_gram1242_run0 : Option (Grid 11) := box17503_6_gram1242_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1242_run0_eq : (box17503_6_gram1240_right.bind (run row17503Orientation.signs 8 0x8094905292a89285a943954354a1a9819381438153a851a850a884a1a381a0818031)) = box17503_6_gram1242_run0 := by decide +kernel

private def box17503_6_gram1242_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1242_run0.bind (run row17503Orientation.signs 8 0x8094905292a89285a943954354a1a9819381))).map Grid.toRows)
private def box17503_6_gram1242_run8 : Option (Grid 11) := box17503_6_gram1242_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1242_run8_eq : (box17503_6_gram1242_run0.bind (run row17503Orientation.signs 8 0x8094905292a89285a943954354a1a9819381)) = box17503_6_gram1242_run8 := by decide +kernel

private def box17503_6_gram1242_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1242_run8.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_6_gram1242_run16 : Option (Grid 11) := box17503_6_gram1242_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1242_run16_eq : (box17503_6_gram1242_run8.bind (run row17503Orientation.signs 1 0x8094)) = box17503_6_gram1242_run16 := by decide +kernel

private theorem box17503_6_gram1242_run : box17503_6_gram1240_right.bind (run row17503Orientation.signs 17 0x8094905292a89285a943954354a1a9819381438153a851a850a884a1a381a0818031) = box17503_6_gram1242_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x8094905292a89285a943954354a1a9819381438153a851a850a884a1a381a0818031 box17503_6_gram1242_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x8094905292a89285a943954354a1a9819381 box17503_6_gram1242_run8_eq (box17503_6_gram1242_run16_eq))

def box17503_6_gram1242 : Tree 11 := .close 17 0x8094905292a89285a943954354a1a9819381438153a851a850a884a1a381a0818031
private theorem box17503_6_gram1242_checked : box17503_6_gram1242.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1240_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1242_run (by decide +kernel)

def box17503_6_gram1240 : Tree 11 := .split 6 0xa28582a0a28582a0a28582a0 1 8 (135617603363148) box17503_6_gram1241 box17503_6_gram1242
private theorem box17503_6_gram1240_checked : box17503_6_gram1240.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1239_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1240_run box17503_6_gram1240_left_eq box17503_6_gram1240_right_eq box17503_6_gram1241_checked box17503_6_gram1242_checked

private def box17503_6_gram1243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1239_right.bind (run row17503Orientation.signs 8 0x42a0a28582a0a28582a053a8a28554a182a0a31051a8918484a1a081))).map Grid.toRows)
private def box17503_6_gram1243_run0 : Option (Grid 11) := box17503_6_gram1243_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1243_run0_eq : (box17503_6_gram1239_right.bind (run row17503Orientation.signs 8 0x42a0a28582a0a28582a053a8a28554a182a0a31051a8918484a1a081)) = box17503_6_gram1243_run0 := by decide +kernel

private def box17503_6_gram1243_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1243_run0.bind (run row17503Orientation.signs 6 0x42a0a28582a0a28582a053a8))).map Grid.toRows)
private def box17503_6_gram1243_run8 : Option (Grid 11) := box17503_6_gram1243_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1243_run8_eq : (box17503_6_gram1243_run0.bind (run row17503Orientation.signs 6 0x42a0a28582a0a28582a053a8)) = box17503_6_gram1243_run8 := by decide +kernel

private theorem box17503_6_gram1243_run : box17503_6_gram1239_right.bind (run row17503Orientation.signs 14 0x42a0a28582a0a28582a053a8a28554a182a0a31051a8918484a1a081) = box17503_6_gram1243_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x42a0a28582a0a28582a053a8a28554a182a0a31051a8918484a1a081 box17503_6_gram1243_run0_eq (box17503_6_gram1243_run8_eq)

private def box17503_6_gram1243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1243_run8 0 0 1 8 (135617603363148) false).map Grid.toRows)
private def box17503_6_gram1243_left : Option (Grid 11) := box17503_6_gram1243_leftRows.map Grid.ofRows
private theorem box17503_6_gram1243_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1243_run8 0 0 1 8 (135617603363148) false = box17503_6_gram1243_left := by decide +kernel

private def box17503_6_gram1243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1243_run8 0 0 1 8 (135617603363148) true).map Grid.toRows)
private def box17503_6_gram1243_right : Option (Grid 11) := box17503_6_gram1243_rightRows.map Grid.ofRows
private theorem box17503_6_gram1243_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1243_run8 0 0 1 8 (135617603363148) true = box17503_6_gram1243_right := by decide +kernel

private def box17503_6_gram1244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1243_left.bind (run row17503Orientation.signs 8 0x509450929582905254a19081923182a021a0324032a851a850a84298928591849084954384a140a193814381a0818031))).map Grid.toRows)
private def box17503_6_gram1244_run0 : Option (Grid 11) := box17503_6_gram1244_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1244_run0_eq : (box17503_6_gram1243_left.bind (run row17503Orientation.signs 8 0x509450929582905254a19081923182a021a0324032a851a850a84298928591849084954384a140a193814381a0818031)) = box17503_6_gram1244_run0 := by decide +kernel

private def box17503_6_gram1244_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1244_run0.bind (run row17503Orientation.signs 8 0x509450929582905254a19081923182a021a0324032a851a850a8429892859184))).map Grid.toRows)
private def box17503_6_gram1244_run8 : Option (Grid 11) := box17503_6_gram1244_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1244_run8_eq : (box17503_6_gram1244_run0.bind (run row17503Orientation.signs 8 0x509450929582905254a19081923182a021a0324032a851a850a8429892859184)) = box17503_6_gram1244_run8 := by decide +kernel

private def box17503_6_gram1244_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1244_run8.bind (run row17503Orientation.signs 8 0x509450929582905254a19081923182a0))).map Grid.toRows)
private def box17503_6_gram1244_run16 : Option (Grid 11) := box17503_6_gram1244_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1244_run16_eq : (box17503_6_gram1244_run8.bind (run row17503Orientation.signs 8 0x509450929582905254a19081923182a0)) = box17503_6_gram1244_run16 := by decide +kernel

private theorem box17503_6_gram1244_run : box17503_6_gram1243_left.bind (run row17503Orientation.signs 24 0x509450929582905254a19081923182a021a0324032a851a850a84298928591849084954384a140a193814381a0818031) = box17503_6_gram1244_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x509450929582905254a19081923182a021a0324032a851a850a84298928591849084954384a140a193814381a0818031 box17503_6_gram1244_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x509450929582905254a19081923182a021a0324032a851a850a8429892859184 box17503_6_gram1244_run8_eq (box17503_6_gram1244_run16_eq))

def box17503_6_gram1244 : Tree 11 := .close 24 0x509450929582905254a19081923182a021a0324032a851a850a84298928591849084954384a140a193814381a0818031
private theorem box17503_6_gram1244_checked : box17503_6_gram1244.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1243_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1244_run (by decide +kernel)

private def box17503_6_gram1245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1243_right.bind (run row17503Orientation.signs 8 0x91323291923193213240213032a993a832a84298918492a3a94384a140a1a981a38193814381))).map Grid.toRows)
private def box17503_6_gram1245_run0 : Option (Grid 11) := box17503_6_gram1245_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1245_run0_eq : (box17503_6_gram1243_right.bind (run row17503Orientation.signs 8 0x91323291923193213240213032a993a832a84298918492a3a94384a140a1a981a38193814381)) = box17503_6_gram1245_run0 := by decide +kernel

private def box17503_6_gram1245_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1245_run0.bind (run row17503Orientation.signs 8 0x91323291923193213240213032a993a832a842989184))).map Grid.toRows)
private def box17503_6_gram1245_run8 : Option (Grid 11) := box17503_6_gram1245_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1245_run8_eq : (box17503_6_gram1245_run0.bind (run row17503Orientation.signs 8 0x91323291923193213240213032a993a832a842989184)) = box17503_6_gram1245_run8 := by decide +kernel

private def box17503_6_gram1245_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1245_run8.bind (run row17503Orientation.signs 3 0x913232919231))).map Grid.toRows)
private def box17503_6_gram1245_run16 : Option (Grid 11) := box17503_6_gram1245_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1245_run16_eq : (box17503_6_gram1245_run8.bind (run row17503Orientation.signs 3 0x913232919231)) = box17503_6_gram1245_run16 := by decide +kernel

private theorem box17503_6_gram1245_run : box17503_6_gram1243_right.bind (run row17503Orientation.signs 19 0x91323291923193213240213032a993a832a84298918492a3a94384a140a1a981a38193814381) = box17503_6_gram1245_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x91323291923193213240213032a993a832a84298918492a3a94384a140a1a981a38193814381 box17503_6_gram1245_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x91323291923193213240213032a993a832a842989184 box17503_6_gram1245_run8_eq (box17503_6_gram1245_run16_eq))

def box17503_6_gram1245 : Tree 11 := .close 19 0x91323291923193213240213032a993a832a84298918492a3a94384a140a1a981a38193814381
private theorem box17503_6_gram1245_checked : box17503_6_gram1245.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1243_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1245_run (by decide +kernel)

def box17503_6_gram1243 : Tree 11 := .split 14 0x42a0a28582a0a28582a053a8a28554a182a0a31051a8918484a1a081 1 8 (135617603363148) box17503_6_gram1244 box17503_6_gram1245
private theorem box17503_6_gram1243_checked : box17503_6_gram1243.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1239_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1243_run box17503_6_gram1243_left_eq box17503_6_gram1243_right_eq box17503_6_gram1244_checked box17503_6_gram1245_checked

def box17503_6_gram1239 : Tree 11 := .split 8 0x904151a450a4918484a154a140a1a081 8 10 (-31870477412520) box17503_6_gram1240 box17503_6_gram1243
private theorem box17503_6_gram1239_checked : box17503_6_gram1239.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1238_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1239_run box17503_6_gram1239_left_eq box17503_6_gram1239_right_eq box17503_6_gram1240_checked box17503_6_gram1243_checked

private def box17503_6_gram1246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1238_right.bind (run row17503Orientation.signs 4 0x51a454a151a8a041))).map Grid.toRows)
private def box17503_6_gram1246_run0 : Option (Grid 11) := box17503_6_gram1246_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1246_run0_eq : (box17503_6_gram1238_right.bind (run row17503Orientation.signs 4 0x51a454a151a8a041)) = box17503_6_gram1246_run0 := by decide +kernel

private theorem box17503_6_gram1246_run : box17503_6_gram1238_right.bind (run row17503Orientation.signs 4 0x51a454a151a8a041) = box17503_6_gram1246_run0 :=
  box17503_6_gram1246_run0_eq

private def box17503_6_gram1246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1246_run0 0 0 8 10 (-31870477412520) false).map Grid.toRows)
private def box17503_6_gram1246_left : Option (Grid 11) := box17503_6_gram1246_leftRows.map Grid.ofRows
private theorem box17503_6_gram1246_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1246_run0 0 0 8 10 (-31870477412520) false = box17503_6_gram1246_left := by decide +kernel

private def box17503_6_gram1246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1246_run0 0 0 8 10 (-31870477412520) true).map Grid.toRows)
private def box17503_6_gram1246_right : Option (Grid 11) := box17503_6_gram1246_rightRows.map Grid.ofRows
private theorem box17503_6_gram1246_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1246_run0 0 0 8 10 (-31870477412520) true = box17503_6_gram1246_right := by decide +kernel

private def box17503_6_gram1247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1246_left.bind (run row17503Orientation.signs 2 0x51a454a1))).map Grid.toRows)
private def box17503_6_gram1247_run0 : Option (Grid 11) := box17503_6_gram1247_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1247_run0_eq : (box17503_6_gram1246_left.bind (run row17503Orientation.signs 2 0x51a454a1)) = box17503_6_gram1247_run0 := by decide +kernel

private theorem box17503_6_gram1247_run : box17503_6_gram1246_left.bind (run row17503Orientation.signs 2 0x51a454a1) = box17503_6_gram1247_run0 :=
  box17503_6_gram1247_run0_eq

private def box17503_6_gram1247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1247_run0 0 0 1 8 (135617603363148) false).map Grid.toRows)
private def box17503_6_gram1247_left : Option (Grid 11) := box17503_6_gram1247_leftRows.map Grid.ofRows
private theorem box17503_6_gram1247_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1247_run0 0 0 1 8 (135617603363148) false = box17503_6_gram1247_left := by decide +kernel

private def box17503_6_gram1247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1247_run0 0 0 1 8 (135617603363148) true).map Grid.toRows)
private def box17503_6_gram1247_right : Option (Grid 11) := box17503_6_gram1247_rightRows.map Grid.ofRows
private theorem box17503_6_gram1247_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1247_run0 0 0 1 8 (135617603363148) true = box17503_6_gram1247_right := by decide +kernel

private def box17503_6_gram1248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1247_left.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954354a1a98193814381904182a0a25053a850a850a4918484a140a1a381a0818031))).map Grid.toRows)
private def box17503_6_gram1248_run0 : Option (Grid 11) := box17503_6_gram1248_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1248_run0_eq : (box17503_6_gram1247_left.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954354a1a98193814381904182a0a25053a850a850a4918484a140a1a381a0818031)) = box17503_6_gram1248_run0 := by decide +kernel

private def box17503_6_gram1248_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1248_run0.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954354a1a98193814381904182a0a25053a8))).map Grid.toRows)
private def box17503_6_gram1248_run8 : Option (Grid 11) := box17503_6_gram1248_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1248_run8_eq : (box17503_6_gram1248_run0.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954354a1a98193814381904182a0a25053a8)) = box17503_6_gram1248_run8 := by decide +kernel

private def box17503_6_gram1248_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1248_run8.bind (run row17503Orientation.signs 7 0x8094905292a8a2859285a9439543))).map Grid.toRows)
private def box17503_6_gram1248_run16 : Option (Grid 11) := box17503_6_gram1248_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1248_run16_eq : (box17503_6_gram1248_run8.bind (run row17503Orientation.signs 7 0x8094905292a8a2859285a9439543)) = box17503_6_gram1248_run16 := by decide +kernel

private theorem box17503_6_gram1248_run : box17503_6_gram1247_left.bind (run row17503Orientation.signs 23 0x8094905292a8a2859285a943954354a1a98193814381904182a0a25053a850a850a4918484a140a1a381a0818031) = box17503_6_gram1248_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x8094905292a8a2859285a943954354a1a98193814381904182a0a25053a850a850a4918484a140a1a381a0818031 box17503_6_gram1248_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x8094905292a8a2859285a943954354a1a98193814381904182a0a25053a8 box17503_6_gram1248_run8_eq (box17503_6_gram1248_run16_eq))

def box17503_6_gram1248 : Tree 11 := .close 23 0x8094905292a8a2859285a943954354a1a98193814381904182a0a25053a850a850a4918484a140a1a381a0818031
private theorem box17503_6_gram1248_checked : box17503_6_gram1248.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1247_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1248_run (by decide +kernel)

private def box17503_6_gram1249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1247_right.bind (run row17503Orientation.signs 8 0x312032a8219882a5a285928591a495a3a293a94382a0321093a8a285a94393814381a94182a0215053a891a851a850a8918484a150a1a381a0818031))).map Grid.toRows)
private def box17503_6_gram1249_run0 : Option (Grid 11) := box17503_6_gram1249_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1249_run0_eq : (box17503_6_gram1247_right.bind (run row17503Orientation.signs 8 0x312032a8219882a5a285928591a495a3a293a94382a0321093a8a285a94393814381a94182a0215053a891a851a850a8918484a150a1a381a0818031)) = box17503_6_gram1249_run0 := by decide +kernel

private def box17503_6_gram1249_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1249_run0.bind (run row17503Orientation.signs 8 0x312032a8219882a5a285928591a495a3a293a94382a0321093a8a285a94393814381a94182a0215053a891a8))).map Grid.toRows)
private def box17503_6_gram1249_run8 : Option (Grid 11) := box17503_6_gram1249_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1249_run8_eq : (box17503_6_gram1249_run0.bind (run row17503Orientation.signs 8 0x312032a8219882a5a285928591a495a3a293a94382a0321093a8a285a94393814381a94182a0215053a891a8)) = box17503_6_gram1249_run8 := by decide +kernel

private def box17503_6_gram1249_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1249_run8.bind (run row17503Orientation.signs 8 0x312032a8219882a5a285928591a495a3a293a94382a0321093a8a285))).map Grid.toRows)
private def box17503_6_gram1249_run16 : Option (Grid 11) := box17503_6_gram1249_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1249_run16_eq : (box17503_6_gram1249_run8.bind (run row17503Orientation.signs 8 0x312032a8219882a5a285928591a495a3a293a94382a0321093a8a285)) = box17503_6_gram1249_run16 := by decide +kernel

private def box17503_6_gram1249_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1249_run16.bind (run row17503Orientation.signs 6 0x312032a8219882a5a2859285))).map Grid.toRows)
private def box17503_6_gram1249_run24 : Option (Grid 11) := box17503_6_gram1249_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1249_run24_eq : (box17503_6_gram1249_run16.bind (run row17503Orientation.signs 6 0x312032a8219882a5a2859285)) = box17503_6_gram1249_run24 := by decide +kernel

private theorem box17503_6_gram1249_run : box17503_6_gram1247_right.bind (run row17503Orientation.signs 30 0x312032a8219882a5a285928591a495a3a293a94382a0321093a8a285a94393814381a94182a0215053a891a851a850a8918484a150a1a381a0818031) = box17503_6_gram1249_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x312032a8219882a5a285928591a495a3a293a94382a0321093a8a285a94393814381a94182a0215053a891a851a850a8918484a150a1a381a0818031 box17503_6_gram1249_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x312032a8219882a5a285928591a495a3a293a94382a0321093a8a285a94393814381a94182a0215053a891a8 box17503_6_gram1249_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x312032a8219882a5a285928591a495a3a293a94382a0321093a8a285 box17503_6_gram1249_run16_eq (box17503_6_gram1249_run24_eq)))

def box17503_6_gram1249 : Tree 11 := .close 30 0x312032a8219882a5a285928591a495a3a293a94382a0321093a8a285a94393814381a94182a0215053a891a851a850a8918484a150a1a381a0818031
private theorem box17503_6_gram1249_checked : box17503_6_gram1249.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1247_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1249_run (by decide +kernel)

def box17503_6_gram1247 : Tree 11 := .split 2 0x51a454a1 1 8 (135617603363148) box17503_6_gram1248 box17503_6_gram1249
private theorem box17503_6_gram1247_checked : box17503_6_gram1247.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1246_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1247_run box17503_6_gram1247_left_eq box17503_6_gram1247_right_eq box17503_6_gram1248_checked box17503_6_gram1249_checked

private def box17503_6_gram1250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1246_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a053a8a2519041a31051a8918484a1a081))).map Grid.toRows)
private def box17503_6_gram1250_run0 : Option (Grid 11) := box17503_6_gram1250_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1250_run0_eq : (box17503_6_gram1246_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a053a8a2519041a31051a8918484a1a081)) = box17503_6_gram1250_run0 := by decide +kernel

private def box17503_6_gram1250_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1250_run0.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0))).map Grid.toRows)
private def box17503_6_gram1250_run8 : Option (Grid 11) := box17503_6_gram1250_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1250_run8_eq : (box17503_6_gram1250_run0.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0)) = box17503_6_gram1250_run8 := by decide +kernel

private theorem box17503_6_gram1250_run : box17503_6_gram1246_right.bind (run row17503Orientation.signs 12 0xa28582a0a28582a053a8a2519041a31051a8918484a1a081) = box17503_6_gram1250_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa28582a0a28582a053a8a2519041a31051a8918484a1a081 box17503_6_gram1250_run0_eq (box17503_6_gram1250_run8_eq)

private def box17503_6_gram1250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1250_run8 0 0 1 8 (135617603363148) false).map Grid.toRows)
private def box17503_6_gram1250_left : Option (Grid 11) := box17503_6_gram1250_leftRows.map Grid.ofRows
private theorem box17503_6_gram1250_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1250_run8 0 0 1 8 (135617603363148) false = box17503_6_gram1250_left := by decide +kernel

private def box17503_6_gram1250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1250_run8 0 0 1 8 (135617603363148) true).map Grid.toRows)
private def box17503_6_gram1250_right : Option (Grid 11) := box17503_6_gram1250_rightRows.map Grid.ofRows
private theorem box17503_6_gram1250_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1250_run8 0 0 1 8 (135617603363148) true = box17503_6_gram1250_right := by decide +kernel

private def box17503_6_gram1251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1250_left.bind (run row17503Orientation.signs 8 0x82a992a8a285928595a3a943438182a084a1a981a3819381a0818031))).map Grid.toRows)
private def box17503_6_gram1251_run0 : Option (Grid 11) := box17503_6_gram1251_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1251_run0_eq : (box17503_6_gram1250_left.bind (run row17503Orientation.signs 8 0x82a992a8a285928595a3a943438182a084a1a981a3819381a0818031)) = box17503_6_gram1251_run0 := by decide +kernel

private def box17503_6_gram1251_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1251_run0.bind (run row17503Orientation.signs 6 0x82a992a8a285928595a3a943))).map Grid.toRows)
private def box17503_6_gram1251_run8 : Option (Grid 11) := box17503_6_gram1251_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1251_run8_eq : (box17503_6_gram1251_run0.bind (run row17503Orientation.signs 6 0x82a992a8a285928595a3a943)) = box17503_6_gram1251_run8 := by decide +kernel

private theorem box17503_6_gram1251_run : box17503_6_gram1250_left.bind (run row17503Orientation.signs 14 0x82a992a8a285928595a3a943438182a084a1a981a3819381a0818031) = box17503_6_gram1251_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x82a992a8a285928595a3a943438182a084a1a981a3819381a0818031 box17503_6_gram1251_run0_eq (box17503_6_gram1251_run8_eq)

def box17503_6_gram1251 : Tree 11 := .close 14 0x82a992a8a285928595a3a943438182a084a1a981a3819381a0818031
private theorem box17503_6_gram1251_checked : box17503_6_gram1251.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1250_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1251_run (by decide +kernel)

private def box17503_6_gram1252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1250_right.bind (run row17503Orientation.signs 8 0x809440939052408193a892a890a850a8928595a3a94384a1a9819381438150818031))).map Grid.toRows)
private def box17503_6_gram1252_run0 : Option (Grid 11) := box17503_6_gram1252_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1252_run0_eq : (box17503_6_gram1250_right.bind (run row17503Orientation.signs 8 0x809440939052408193a892a890a850a8928595a3a94384a1a9819381438150818031)) = box17503_6_gram1252_run0 := by decide +kernel

private def box17503_6_gram1252_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1252_run0.bind (run row17503Orientation.signs 8 0x809440939052408193a892a890a850a89285))).map Grid.toRows)
private def box17503_6_gram1252_run8 : Option (Grid 11) := box17503_6_gram1252_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1252_run8_eq : (box17503_6_gram1252_run0.bind (run row17503Orientation.signs 8 0x809440939052408193a892a890a850a89285)) = box17503_6_gram1252_run8 := by decide +kernel

private def box17503_6_gram1252_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1252_run8.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_6_gram1252_run16 : Option (Grid 11) := box17503_6_gram1252_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1252_run16_eq : (box17503_6_gram1252_run8.bind (run row17503Orientation.signs 1 0x8094)) = box17503_6_gram1252_run16 := by decide +kernel

private theorem box17503_6_gram1252_run : box17503_6_gram1250_right.bind (run row17503Orientation.signs 17 0x809440939052408193a892a890a850a8928595a3a94384a1a9819381438150818031) = box17503_6_gram1252_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x809440939052408193a892a890a850a8928595a3a94384a1a9819381438150818031 box17503_6_gram1252_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x809440939052408193a892a890a850a89285 box17503_6_gram1252_run8_eq (box17503_6_gram1252_run16_eq))

def box17503_6_gram1252 : Tree 11 := .close 17 0x809440939052408193a892a890a850a8928595a3a94384a1a9819381438150818031
private theorem box17503_6_gram1252_checked : box17503_6_gram1252.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1250_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1252_run (by decide +kernel)

def box17503_6_gram1250 : Tree 11 := .split 12 0xa28582a0a28582a053a8a2519041a31051a8918484a1a081 1 8 (135617603363148) box17503_6_gram1251 box17503_6_gram1252
private theorem box17503_6_gram1250_checked : box17503_6_gram1250.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1246_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1250_run box17503_6_gram1250_left_eq box17503_6_gram1250_right_eq box17503_6_gram1251_checked box17503_6_gram1252_checked

def box17503_6_gram1246 : Tree 11 := .split 4 0x51a454a151a8a041 8 10 (-31870477412520) box17503_6_gram1247 box17503_6_gram1250
private theorem box17503_6_gram1246_checked : box17503_6_gram1246.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1238_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1246_run box17503_6_gram1246_left_eq box17503_6_gram1246_right_eq box17503_6_gram1247_checked box17503_6_gram1250_checked

def box17503_6_gram1238 : Tree 11 := .split 2 0x51a48031 1 10 (184507073086180) box17503_6_gram1239 box17503_6_gram1246
private theorem box17503_6_gram1238_checked : box17503_6_gram1238.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1234_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1238_run box17503_6_gram1238_left_eq box17503_6_gram1238_right_eq box17503_6_gram1239_checked box17503_6_gram1246_checked

def box17503_6_gram1234 : Tree 11 := .split 0 0x0 1 8 (123295766157314) box17503_6_gram1235 box17503_6_gram1238
private theorem box17503_6_gram1234_checked : box17503_6_gram1234.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1233_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1234_run box17503_6_gram1234_left_eq box17503_6_gram1234_right_eq box17503_6_gram1235_checked box17503_6_gram1238_checked

private def box17503_6_gram1253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1233_right.bind (run row17503Orientation.signs 2 0x84a0a083))).map Grid.toRows)
private def box17503_6_gram1253_run0 : Option (Grid 11) := box17503_6_gram1253_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1253_run0_eq : (box17503_6_gram1233_right.bind (run row17503Orientation.signs 2 0x84a0a083)) = box17503_6_gram1253_run0 := by decide +kernel

private theorem box17503_6_gram1253_run : box17503_6_gram1233_right.bind (run row17503Orientation.signs 2 0x84a0a083) = box17503_6_gram1253_run0 :=
  box17503_6_gram1253_run0_eq

private def box17503_6_gram1253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1253_run0 0 0 1 8 (123295766157314) false).map Grid.toRows)
private def box17503_6_gram1253_left : Option (Grid 11) := box17503_6_gram1253_leftRows.map Grid.ofRows
private theorem box17503_6_gram1253_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1253_run0 0 0 1 8 (123295766157314) false = box17503_6_gram1253_left := by decide +kernel

private def box17503_6_gram1253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1253_run0 0 0 1 8 (123295766157314) true).map Grid.toRows)
private def box17503_6_gram1253_right : Option (Grid 11) := box17503_6_gram1253_rightRows.map Grid.ofRows
private theorem box17503_6_gram1253_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1253_run0 0 0 1 8 (123295766157314) true = box17503_6_gram1253_right := by decide +kernel

private def box17503_6_gram1254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1253_left.bind (run row17503Orientation.signs 8 0x409880949052923195803240431090a842a550a49184a293a9434251a3418431403154a0431093a851a450a4a9434381a341403184a0431093a84381a341403184a054a043104031431043819081a941403184a04310918493814381408184a051a850a8a08140818031))).map Grid.toRows)
private def box17503_6_gram1254_run0 : Option (Grid 11) := box17503_6_gram1254_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1254_run0_eq : (box17503_6_gram1253_left.bind (run row17503Orientation.signs 8 0x409880949052923195803240431090a842a550a49184a293a9434251a3418431403154a0431093a851a450a4a9434381a341403184a0431093a84381a341403184a054a043104031431043819081a941403184a04310918493814381408184a051a850a8a08140818031)) = box17503_6_gram1254_run0 := by decide +kernel

private def box17503_6_gram1254_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1254_run0.bind (run row17503Orientation.signs 8 0x409880949052923195803240431090a842a550a49184a293a9434251a3418431403154a0431093a851a450a4a9434381a341403184a0431093a84381a341403184a054a043104031431043819081a941403184a0431091849381))).map Grid.toRows)
private def box17503_6_gram1254_run8 : Option (Grid 11) := box17503_6_gram1254_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1254_run8_eq : (box17503_6_gram1254_run0.bind (run row17503Orientation.signs 8 0x409880949052923195803240431090a842a550a49184a293a9434251a3418431403154a0431093a851a450a4a9434381a341403184a0431093a84381a341403184a054a043104031431043819081a941403184a0431091849381)) = box17503_6_gram1254_run8 := by decide +kernel

private def box17503_6_gram1254_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1254_run8.bind (run row17503Orientation.signs 8 0x409880949052923195803240431090a842a550a49184a293a9434251a3418431403154a0431093a851a450a4a9434381a341403184a0431093a84381a341403184a054a0431040314310))).map Grid.toRows)
private def box17503_6_gram1254_run16 : Option (Grid 11) := box17503_6_gram1254_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1254_run16_eq : (box17503_6_gram1254_run8.bind (run row17503Orientation.signs 8 0x409880949052923195803240431090a842a550a49184a293a9434251a3418431403154a0431093a851a450a4a9434381a341403184a0431093a84381a341403184a054a0431040314310)) = box17503_6_gram1254_run16 := by decide +kernel

private def box17503_6_gram1254_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1254_run16.bind (run row17503Orientation.signs 8 0x409880949052923195803240431090a842a550a49184a293a9434251a3418431403154a0431093a851a450a4a9434381a341403184a0431093a8))).map Grid.toRows)
private def box17503_6_gram1254_run24 : Option (Grid 11) := box17503_6_gram1254_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1254_run24_eq : (box17503_6_gram1254_run16.bind (run row17503Orientation.signs 8 0x409880949052923195803240431090a842a550a49184a293a9434251a3418431403154a0431093a851a450a4a9434381a341403184a0431093a8)) = box17503_6_gram1254_run24 := by decide +kernel

private def box17503_6_gram1254_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1254_run24.bind (run row17503Orientation.signs 8 0x409880949052923195803240431090a842a550a49184a293a9434251a3418431403154a0431093a851a4))).map Grid.toRows)
private def box17503_6_gram1254_run32 : Option (Grid 11) := box17503_6_gram1254_run32Rows.map Grid.ofRows
private theorem box17503_6_gram1254_run32_eq : (box17503_6_gram1254_run24.bind (run row17503Orientation.signs 8 0x409880949052923195803240431090a842a550a49184a293a9434251a3418431403154a0431093a851a4)) = box17503_6_gram1254_run32 := by decide +kernel

private def box17503_6_gram1254_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1254_run32.bind (run row17503Orientation.signs 8 0x409880949052923195803240431090a842a550a49184a293a943))).map Grid.toRows)
private def box17503_6_gram1254_run40 : Option (Grid 11) := box17503_6_gram1254_run40Rows.map Grid.ofRows
private theorem box17503_6_gram1254_run40_eq : (box17503_6_gram1254_run32.bind (run row17503Orientation.signs 8 0x409880949052923195803240431090a842a550a49184a293a943)) = box17503_6_gram1254_run40 := by decide +kernel

private def box17503_6_gram1254_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1254_run40.bind (run row17503Orientation.signs 5 0x40988094905292319580))).map Grid.toRows)
private def box17503_6_gram1254_run48 : Option (Grid 11) := box17503_6_gram1254_run48Rows.map Grid.ofRows
private theorem box17503_6_gram1254_run48_eq : (box17503_6_gram1254_run40.bind (run row17503Orientation.signs 5 0x40988094905292319580)) = box17503_6_gram1254_run48 := by decide +kernel

private theorem box17503_6_gram1254_run : box17503_6_gram1253_left.bind (run row17503Orientation.signs 53 0x409880949052923195803240431090a842a550a49184a293a9434251a3418431403154a0431093a851a450a4a9434381a341403184a0431093a84381a341403184a054a043104031431043819081a941403184a04310918493814381408184a051a850a8a08140818031) = box17503_6_gram1254_run48 :=
  run_from_eq row17503Orientation.signs 8 45 0x409880949052923195803240431090a842a550a49184a293a9434251a3418431403154a0431093a851a450a4a9434381a341403184a0431093a84381a341403184a054a043104031431043819081a941403184a04310918493814381408184a051a850a8a08140818031 box17503_6_gram1254_run0_eq (run_from_eq row17503Orientation.signs 8 37 0x409880949052923195803240431090a842a550a49184a293a9434251a3418431403154a0431093a851a450a4a9434381a341403184a0431093a84381a341403184a054a043104031431043819081a941403184a0431091849381 box17503_6_gram1254_run8_eq (run_from_eq row17503Orientation.signs 8 29 0x409880949052923195803240431090a842a550a49184a293a9434251a3418431403154a0431093a851a450a4a9434381a341403184a0431093a84381a341403184a054a0431040314310 box17503_6_gram1254_run16_eq (run_from_eq row17503Orientation.signs 8 21 0x409880949052923195803240431090a842a550a49184a293a9434251a3418431403154a0431093a851a450a4a9434381a341403184a0431093a8 box17503_6_gram1254_run24_eq (run_from_eq row17503Orientation.signs 8 13 0x409880949052923195803240431090a842a550a49184a293a9434251a3418431403154a0431093a851a4 box17503_6_gram1254_run32_eq (run_from_eq row17503Orientation.signs 8 5 0x409880949052923195803240431090a842a550a49184a293a943 box17503_6_gram1254_run40_eq (box17503_6_gram1254_run48_eq))))))

def box17503_6_gram1254 : Tree 11 := .close 53 0x409880949052923195803240431090a842a550a49184a293a9434251a3418431403154a0431093a851a450a4a9434381a341403184a0431093a84381a341403184a054a043104031431043819081a941403184a04310918493814381408184a051a850a8a08140818031
private theorem box17503_6_gram1254_checked : box17503_6_gram1254.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1253_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1254_run (by decide +kernel)

private def box17503_6_gram1255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1253_right.bind (run row17503Orientation.signs 6 0x9031918484a19381a0818031))).map Grid.toRows)
private def box17503_6_gram1255_run0 : Option (Grid 11) := box17503_6_gram1255_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1255_run0_eq : (box17503_6_gram1253_right.bind (run row17503Orientation.signs 6 0x9031918484a19381a0818031)) = box17503_6_gram1255_run0 := by decide +kernel

private theorem box17503_6_gram1255_run : box17503_6_gram1253_right.bind (run row17503Orientation.signs 6 0x9031918484a19381a0818031) = box17503_6_gram1255_run0 :=
  box17503_6_gram1255_run0_eq

private def box17503_6_gram1255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1255_run0 0 0 1 10 (184507073086180) false).map Grid.toRows)
private def box17503_6_gram1255_left : Option (Grid 11) := box17503_6_gram1255_leftRows.map Grid.ofRows
private theorem box17503_6_gram1255_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1255_run0 0 0 1 10 (184507073086180) false = box17503_6_gram1255_left := by decide +kernel

private def box17503_6_gram1255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1255_run0 0 0 1 10 (184507073086180) true).map Grid.toRows)
private def box17503_6_gram1255_right : Option (Grid 11) := box17503_6_gram1255_rightRows.map Grid.ofRows
private theorem box17503_6_gram1255_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1255_run0 0 0 1 10 (184507073086180) true = box17503_6_gram1255_right := by decide +kernel

private def box17503_6_gram1256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1255_left.bind (run row17503Orientation.signs 8 0x82a0a25151a454a151a454a193814381431051a851a4918484a140a1a081))).map Grid.toRows)
private def box17503_6_gram1256_run0 : Option (Grid 11) := box17503_6_gram1256_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1256_run0_eq : (box17503_6_gram1255_left.bind (run row17503Orientation.signs 8 0x82a0a25151a454a151a454a193814381431051a851a4918484a140a1a081)) = box17503_6_gram1256_run0 := by decide +kernel

private def box17503_6_gram1256_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1256_run0.bind (run row17503Orientation.signs 7 0x82a0a25151a454a151a454a19381))).map Grid.toRows)
private def box17503_6_gram1256_run8 : Option (Grid 11) := box17503_6_gram1256_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1256_run8_eq : (box17503_6_gram1256_run0.bind (run row17503Orientation.signs 7 0x82a0a25151a454a151a454a19381)) = box17503_6_gram1256_run8 := by decide +kernel

private theorem box17503_6_gram1256_run : box17503_6_gram1255_left.bind (run row17503Orientation.signs 15 0x82a0a25151a454a151a454a193814381431051a851a4918484a140a1a081) = box17503_6_gram1256_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x82a0a25151a454a151a454a193814381431051a851a4918484a140a1a081 box17503_6_gram1256_run0_eq (box17503_6_gram1256_run8_eq)

private def box17503_6_gram1256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1256_run8 0 0 8 10 (-6431044800243) false).map Grid.toRows)
private def box17503_6_gram1256_left : Option (Grid 11) := box17503_6_gram1256_leftRows.map Grid.ofRows
private theorem box17503_6_gram1256_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1256_run8 0 0 8 10 (-6431044800243) false = box17503_6_gram1256_left := by decide +kernel

private def box17503_6_gram1256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1256_run8 0 0 8 10 (-6431044800243) true).map Grid.toRows)
private def box17503_6_gram1256_right : Option (Grid 11) := box17503_6_gram1256_rightRows.map Grid.ofRows
private theorem box17503_6_gram1256_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1256_run8 0 0 8 10 (-6431044800243) true = box17503_6_gram1256_right := by decide +kernel

private def box17503_6_gram1257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1256_left.bind (run row17503Orientation.signs 8 0x943242a1923193212130321091a421a442939243a982a9819381a24032404298a28591a4a982923182a042a021a032a8a28582a0a28582a0a285a981a380))).map Grid.toRows)
private def box17503_6_gram1257_run0 : Option (Grid 11) := box17503_6_gram1257_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1257_run0_eq : (box17503_6_gram1256_left.bind (run row17503Orientation.signs 8 0x943242a1923193212130321091a421a442939243a982a9819381a24032404298a28591a4a982923182a042a021a032a8a28582a0a28582a0a285a981a380)) = box17503_6_gram1257_run0 := by decide +kernel

private def box17503_6_gram1257_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1257_run0.bind (run row17503Orientation.signs 8 0x943242a1923193212130321091a421a442939243a982a9819381a24032404298a28591a4a982923182a042a021a0))).map Grid.toRows)
private def box17503_6_gram1257_run8 : Option (Grid 11) := box17503_6_gram1257_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1257_run8_eq : (box17503_6_gram1257_run0.bind (run row17503Orientation.signs 8 0x943242a1923193212130321091a421a442939243a982a9819381a24032404298a28591a4a982923182a042a021a0)) = box17503_6_gram1257_run8 := by decide +kernel

private def box17503_6_gram1257_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1257_run8.bind (run row17503Orientation.signs 8 0x943242a1923193212130321091a421a442939243a982a9819381a2403240))).map Grid.toRows)
private def box17503_6_gram1257_run16 : Option (Grid 11) := box17503_6_gram1257_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1257_run16_eq : (box17503_6_gram1257_run8.bind (run row17503Orientation.signs 8 0x943242a1923193212130321091a421a442939243a982a9819381a2403240)) = box17503_6_gram1257_run16 := by decide +kernel

private def box17503_6_gram1257_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1257_run16.bind (run row17503Orientation.signs 7 0x943242a1923193212130321091a4))).map Grid.toRows)
private def box17503_6_gram1257_run24 : Option (Grid 11) := box17503_6_gram1257_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1257_run24_eq : (box17503_6_gram1257_run16.bind (run row17503Orientation.signs 7 0x943242a1923193212130321091a4)) = box17503_6_gram1257_run24 := by decide +kernel

private theorem box17503_6_gram1257_run : box17503_6_gram1256_left.bind (run row17503Orientation.signs 31 0x943242a1923193212130321091a421a442939243a982a9819381a24032404298a28591a4a982923182a042a021a032a8a28582a0a28582a0a285a981a380) = box17503_6_gram1257_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x943242a1923193212130321091a421a442939243a982a9819381a24032404298a28591a4a982923182a042a021a032a8a28582a0a28582a0a285a981a380 box17503_6_gram1257_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x943242a1923193212130321091a421a442939243a982a9819381a24032404298a28591a4a982923182a042a021a0 box17503_6_gram1257_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x943242a1923193212130321091a421a442939243a982a9819381a2403240 box17503_6_gram1257_run16_eq (box17503_6_gram1257_run24_eq)))

def box17503_6_gram1257 : Tree 11 := .close 31 0x943242a1923193212130321091a421a442939243a982a9819381a24032404298a28591a4a982923182a042a021a032a8a28582a0a28582a0a285a981a380
private theorem box17503_6_gram1257_checked : box17503_6_gram1257.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1256_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1257_run (by decide +kernel)

private def box17503_6_gram1258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1256_right.bind (run row17503Orientation.signs 8 0x90626032923121303210219332a093a890a83285a94382a093a853a8a251a941a380431051a8a285918484a140a1a081))).map Grid.toRows)
private def box17503_6_gram1258_run0 : Option (Grid 11) := box17503_6_gram1258_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1258_run0_eq : (box17503_6_gram1256_right.bind (run row17503Orientation.signs 8 0x90626032923121303210219332a093a890a83285a94382a093a853a8a251a941a380431051a8a285918484a140a1a081)) = box17503_6_gram1258_run0 := by decide +kernel

private def box17503_6_gram1258_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1258_run0.bind (run row17503Orientation.signs 8 0x90626032923121303210219332a093a890a83285a94382a093a853a8a251a941))).map Grid.toRows)
private def box17503_6_gram1258_run8 : Option (Grid 11) := box17503_6_gram1258_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1258_run8_eq : (box17503_6_gram1258_run0.bind (run row17503Orientation.signs 8 0x90626032923121303210219332a093a890a83285a94382a093a853a8a251a941)) = box17503_6_gram1258_run8 := by decide +kernel

private def box17503_6_gram1258_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1258_run8.bind (run row17503Orientation.signs 8 0x90626032923121303210219332a093a8))).map Grid.toRows)
private def box17503_6_gram1258_run16 : Option (Grid 11) := box17503_6_gram1258_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1258_run16_eq : (box17503_6_gram1258_run8.bind (run row17503Orientation.signs 8 0x90626032923121303210219332a093a8)) = box17503_6_gram1258_run16 := by decide +kernel

private theorem box17503_6_gram1258_run : box17503_6_gram1256_right.bind (run row17503Orientation.signs 24 0x90626032923121303210219332a093a890a83285a94382a093a853a8a251a941a380431051a8a285918484a140a1a081) = box17503_6_gram1258_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x90626032923121303210219332a093a890a83285a94382a093a853a8a251a941a380431051a8a285918484a140a1a081 box17503_6_gram1258_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x90626032923121303210219332a093a890a83285a94382a093a853a8a251a941 box17503_6_gram1258_run8_eq (box17503_6_gram1258_run16_eq))

def box17503_6_gram1258 : Tree 11 := .close 24 0x90626032923121303210219332a093a890a83285a94382a093a853a8a251a941a380431051a8a285918484a140a1a081
private theorem box17503_6_gram1258_checked : box17503_6_gram1258.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1256_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1258_run (by decide +kernel)

def box17503_6_gram1256 : Tree 11 := .split 15 0x82a0a25151a454a151a454a193814381431051a851a4918484a140a1a081 8 10 (-6431044800243) box17503_6_gram1257 box17503_6_gram1258
private theorem box17503_6_gram1256_checked : box17503_6_gram1256.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1255_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1256_run box17503_6_gram1256_left_eq box17503_6_gram1256_right_eq box17503_6_gram1257_checked box17503_6_gram1258_checked

private def box17503_6_gram1259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1255_right.bind (run row17503Orientation.signs 8 0x51a454a151a454a151a851a4918484a1a041))).map Grid.toRows)
private def box17503_6_gram1259_run0 : Option (Grid 11) := box17503_6_gram1259_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1259_run0_eq : (box17503_6_gram1255_right.bind (run row17503Orientation.signs 8 0x51a454a151a454a151a851a4918484a1a041)) = box17503_6_gram1259_run0 := by decide +kernel

private def box17503_6_gram1259_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1259_run0.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_6_gram1259_run8 : Option (Grid 11) := box17503_6_gram1259_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1259_run8_eq : (box17503_6_gram1259_run0.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_6_gram1259_run8 := by decide +kernel

private theorem box17503_6_gram1259_run : box17503_6_gram1255_right.bind (run row17503Orientation.signs 9 0x51a454a151a454a151a851a4918484a1a041) = box17503_6_gram1259_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x51a454a151a454a151a851a4918484a1a041 box17503_6_gram1259_run0_eq (box17503_6_gram1259_run8_eq)

private def box17503_6_gram1259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1259_run8 0 0 8 10 (-6431044800243) false).map Grid.toRows)
private def box17503_6_gram1259_left : Option (Grid 11) := box17503_6_gram1259_leftRows.map Grid.ofRows
private theorem box17503_6_gram1259_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1259_run8 0 0 8 10 (-6431044800243) false = box17503_6_gram1259_left := by decide +kernel

private def box17503_6_gram1259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1259_run8 0 0 8 10 (-6431044800243) true).map Grid.toRows)
private def box17503_6_gram1259_right : Option (Grid 11) := box17503_6_gram1259_rightRows.map Grid.ofRows
private theorem box17503_6_gram1259_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1259_run8 0 0 8 10 (-6431044800243) true = box17503_6_gram1259_right := by decide +kernel

private def box17503_6_gram1260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1259_left.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a285425182a0))).map Grid.toRows)
private def box17503_6_gram1260_run0 : Option (Grid 11) := box17503_6_gram1260_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1260_run0_eq : (box17503_6_gram1259_left.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a285425182a0)) = box17503_6_gram1260_run0 := by decide +kernel

private theorem box17503_6_gram1260_run : box17503_6_gram1259_left.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a285425182a0) = box17503_6_gram1260_run0 :=
  box17503_6_gram1260_run0_eq

private def box17503_6_gram1260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1260_run0 0 0 1 8 (135617603363148) false).map Grid.toRows)
private def box17503_6_gram1260_left : Option (Grid 11) := box17503_6_gram1260_leftRows.map Grid.ofRows
private theorem box17503_6_gram1260_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1260_run0 0 0 1 8 (135617603363148) false = box17503_6_gram1260_left := by decide +kernel

private def box17503_6_gram1260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1260_run0 0 0 1 8 (135617603363148) true).map Grid.toRows)
private def box17503_6_gram1260_right : Option (Grid 11) := box17503_6_gram1260_rightRows.map Grid.ofRows
private theorem box17503_6_gram1260_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1260_run0 0 0 1 8 (135617603363148) true = box17503_6_gram1260_right := by decide +kernel

private def box17503_6_gram1261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1260_left.bind (run row17503Orientation.signs 8 0x9321324042302130432032a993a84298918492a3a94384a140a1a981a38193814381))).map Grid.toRows)
private def box17503_6_gram1261_run0 : Option (Grid 11) := box17503_6_gram1261_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1261_run0_eq : (box17503_6_gram1260_left.bind (run row17503Orientation.signs 8 0x9321324042302130432032a993a84298918492a3a94384a140a1a981a38193814381)) = box17503_6_gram1261_run0 := by decide +kernel

private def box17503_6_gram1261_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1261_run0.bind (run row17503Orientation.signs 8 0x9321324042302130432032a993a842989184))).map Grid.toRows)
private def box17503_6_gram1261_run8 : Option (Grid 11) := box17503_6_gram1261_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1261_run8_eq : (box17503_6_gram1261_run0.bind (run row17503Orientation.signs 8 0x9321324042302130432032a993a842989184)) = box17503_6_gram1261_run8 := by decide +kernel

private def box17503_6_gram1261_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1261_run8.bind (run row17503Orientation.signs 1 0x9321))).map Grid.toRows)
private def box17503_6_gram1261_run16 : Option (Grid 11) := box17503_6_gram1261_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1261_run16_eq : (box17503_6_gram1261_run8.bind (run row17503Orientation.signs 1 0x9321)) = box17503_6_gram1261_run16 := by decide +kernel

private theorem box17503_6_gram1261_run : box17503_6_gram1260_left.bind (run row17503Orientation.signs 17 0x9321324042302130432032a993a84298918492a3a94384a140a1a981a38193814381) = box17503_6_gram1261_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x9321324042302130432032a993a84298918492a3a94384a140a1a981a38193814381 box17503_6_gram1261_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x9321324042302130432032a993a842989184 box17503_6_gram1261_run8_eq (box17503_6_gram1261_run16_eq))

def box17503_6_gram1261 : Tree 11 := .close 17 0x9321324042302130432032a993a84298918492a3a94384a140a1a981a38193814381
private theorem box17503_6_gram1261_checked : box17503_6_gram1261.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1260_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1261_run (by decide +kernel)

private def box17503_6_gram1262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1260_right.bind (run row17503Orientation.signs 8 0x328082a932a993a892a892a3a943a981a38193814381))).map Grid.toRows)
private def box17503_6_gram1262_run0 : Option (Grid 11) := box17503_6_gram1262_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1262_run0_eq : (box17503_6_gram1260_right.bind (run row17503Orientation.signs 8 0x328082a932a993a892a892a3a943a981a38193814381)) = box17503_6_gram1262_run0 := by decide +kernel

private def box17503_6_gram1262_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1262_run0.bind (run row17503Orientation.signs 3 0x328082a932a9))).map Grid.toRows)
private def box17503_6_gram1262_run8 : Option (Grid 11) := box17503_6_gram1262_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1262_run8_eq : (box17503_6_gram1262_run0.bind (run row17503Orientation.signs 3 0x328082a932a9)) = box17503_6_gram1262_run8 := by decide +kernel

private theorem box17503_6_gram1262_run : box17503_6_gram1260_right.bind (run row17503Orientation.signs 11 0x328082a932a993a892a892a3a943a981a38193814381) = box17503_6_gram1262_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x328082a932a993a892a892a3a943a981a38193814381 box17503_6_gram1262_run0_eq (box17503_6_gram1262_run8_eq)

def box17503_6_gram1262 : Tree 11 := .close 11 0x328082a932a993a892a892a3a943a981a38193814381
private theorem box17503_6_gram1262_checked : box17503_6_gram1262.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1260_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1262_run (by decide +kernel)

def box17503_6_gram1260 : Tree 11 := .split 7 0xa28582a0a28582a0a285425182a0 1 8 (135617603363148) box17503_6_gram1261 box17503_6_gram1262
private theorem box17503_6_gram1260_checked : box17503_6_gram1260.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1259_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1260_run box17503_6_gram1260_left_eq box17503_6_gram1260_right_eq box17503_6_gram1261_checked box17503_6_gram1262_checked

private def box17503_6_gram1263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1259_right.bind (run row17503Orientation.signs 8 0xa194a9329132a2512130321021a551a4a29354a132a0213093a8328551a4a94354a1a25182a093a851a454a14381a251a941a380431053a851a8a28584a140a1a081))).map Grid.toRows)
private def box17503_6_gram1263_run0 : Option (Grid 11) := box17503_6_gram1263_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1263_run0_eq : (box17503_6_gram1259_right.bind (run row17503Orientation.signs 8 0xa194a9329132a2512130321021a551a4a29354a132a0213093a8328551a4a94354a1a25182a093a851a454a14381a251a941a380431053a851a8a28584a140a1a081)) = box17503_6_gram1263_run0 := by decide +kernel

private def box17503_6_gram1263_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1263_run0.bind (run row17503Orientation.signs 8 0xa194a9329132a2512130321021a551a4a29354a132a0213093a8328551a4a94354a1a25182a093a851a454a14381a251a941))).map Grid.toRows)
private def box17503_6_gram1263_run8 : Option (Grid 11) := box17503_6_gram1263_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1263_run8_eq : (box17503_6_gram1263_run0.bind (run row17503Orientation.signs 8 0xa194a9329132a2512130321021a551a4a29354a132a0213093a8328551a4a94354a1a25182a093a851a454a14381a251a941)) = box17503_6_gram1263_run8 := by decide +kernel

private def box17503_6_gram1263_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1263_run8.bind (run row17503Orientation.signs 8 0xa194a9329132a2512130321021a551a4a29354a132a0213093a8328551a4a94354a1))).map Grid.toRows)
private def box17503_6_gram1263_run16 : Option (Grid 11) := box17503_6_gram1263_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1263_run16_eq : (box17503_6_gram1263_run8.bind (run row17503Orientation.signs 8 0xa194a9329132a2512130321021a551a4a29354a132a0213093a8328551a4a94354a1)) = box17503_6_gram1263_run16 := by decide +kernel

private def box17503_6_gram1263_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1263_run16.bind (run row17503Orientation.signs 8 0xa194a9329132a2512130321021a551a4a293))).map Grid.toRows)
private def box17503_6_gram1263_run24 : Option (Grid 11) := box17503_6_gram1263_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1263_run24_eq : (box17503_6_gram1263_run16.bind (run row17503Orientation.signs 8 0xa194a9329132a2512130321021a551a4a293)) = box17503_6_gram1263_run24 := by decide +kernel

private def box17503_6_gram1263_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1263_run24.bind (run row17503Orientation.signs 1 0xa194))).map Grid.toRows)
private def box17503_6_gram1263_run32 : Option (Grid 11) := box17503_6_gram1263_run32Rows.map Grid.ofRows
private theorem box17503_6_gram1263_run32_eq : (box17503_6_gram1263_run24.bind (run row17503Orientation.signs 1 0xa194)) = box17503_6_gram1263_run32 := by decide +kernel

private theorem box17503_6_gram1263_run : box17503_6_gram1259_right.bind (run row17503Orientation.signs 33 0xa194a9329132a2512130321021a551a4a29354a132a0213093a8328551a4a94354a1a25182a093a851a454a14381a251a941a380431053a851a8a28584a140a1a081) = box17503_6_gram1263_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0xa194a9329132a2512130321021a551a4a29354a132a0213093a8328551a4a94354a1a25182a093a851a454a14381a251a941a380431053a851a8a28584a140a1a081 box17503_6_gram1263_run0_eq (run_from_eq row17503Orientation.signs 8 17 0xa194a9329132a2512130321021a551a4a29354a132a0213093a8328551a4a94354a1a25182a093a851a454a14381a251a941 box17503_6_gram1263_run8_eq (run_from_eq row17503Orientation.signs 8 9 0xa194a9329132a2512130321021a551a4a29354a132a0213093a8328551a4a94354a1 box17503_6_gram1263_run16_eq (run_from_eq row17503Orientation.signs 8 1 0xa194a9329132a2512130321021a551a4a293 box17503_6_gram1263_run24_eq (box17503_6_gram1263_run32_eq))))

def box17503_6_gram1263 : Tree 11 := .close 33 0xa194a9329132a2512130321021a551a4a29354a132a0213093a8328551a4a94354a1a25182a093a851a454a14381a251a941a380431053a851a8a28584a140a1a081
private theorem box17503_6_gram1263_checked : box17503_6_gram1263.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1259_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1263_run (by decide +kernel)

def box17503_6_gram1259 : Tree 11 := .split 9 0x51a454a151a454a151a851a4918484a1a041 8 10 (-6431044800243) box17503_6_gram1260 box17503_6_gram1263
private theorem box17503_6_gram1259_checked : box17503_6_gram1259.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1255_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1259_run box17503_6_gram1259_left_eq box17503_6_gram1259_right_eq box17503_6_gram1260_checked box17503_6_gram1263_checked

def box17503_6_gram1255 : Tree 11 := .split 6 0x9031918484a19381a0818031 1 10 (184507073086180) box17503_6_gram1256 box17503_6_gram1259
private theorem box17503_6_gram1255_checked : box17503_6_gram1255.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1253_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1255_run box17503_6_gram1255_left_eq box17503_6_gram1255_right_eq box17503_6_gram1256_checked box17503_6_gram1259_checked

def box17503_6_gram1253 : Tree 11 := .split 2 0x84a0a083 1 8 (123295766157314) box17503_6_gram1254 box17503_6_gram1255
private theorem box17503_6_gram1253_checked : box17503_6_gram1253.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1233_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1253_run box17503_6_gram1253_left_eq box17503_6_gram1253_right_eq box17503_6_gram1254_checked box17503_6_gram1255_checked

def box17503_6_gram1233 : Tree 11 := .split 1 0xa041 8 10 (-19150761106381) box17503_6_gram1234 box17503_6_gram1253
theorem box17503_6_gram1233_checked : box17503_6_gram1233.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1213_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1233_run box17503_6_gram1233_left_eq box17503_6_gram1233_right_eq box17503_6_gram1234_checked box17503_6_gram1253_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
