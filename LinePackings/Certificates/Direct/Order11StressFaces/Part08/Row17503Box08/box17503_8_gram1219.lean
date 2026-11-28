module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

/-! # Gram checks for row 17503 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_8_gram1219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1218_left.bind (run row17503Orientation.signs 2 0xa0838031))).map Grid.toRows)
private def box17503_8_gram1219_run0 : Option (Grid 11) := box17503_8_gram1219_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1219_run0_eq : (box17503_8_gram1218_left.bind (run row17503Orientation.signs 2 0xa0838031)) = box17503_8_gram1219_run0 := by decide +kernel

private theorem box17503_8_gram1219_run : box17503_8_gram1218_left.bind (run row17503Orientation.signs 2 0xa0838031) = box17503_8_gram1219_run0 :=
  box17503_8_gram1219_run0_eq

private def box17503_8_gram1219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1219_run0 0 0 1 10 (134972278045933) false).map Grid.toRows)
private def box17503_8_gram1219_left : Option (Grid 11) := box17503_8_gram1219_leftRows.map Grid.ofRows
private theorem box17503_8_gram1219_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1219_run0 0 0 1 10 (134972278045933) false = box17503_8_gram1219_left := by decide +kernel

private def box17503_8_gram1219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1219_run0 0 0 1 10 (134972278045933) true).map Grid.toRows)
private def box17503_8_gram1219_right : Option (Grid 11) := box17503_8_gram1219_rightRows.map Grid.ofRows
private theorem box17503_8_gram1219_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1219_run0 0 0 1 10 (134972278045933) true = box17503_8_gram1219_right := by decide +kernel

private def box17503_8_gram1220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1219_left.bind (run row17503Orientation.signs 4 0x9183918484a1a081))).map Grid.toRows)
private def box17503_8_gram1220_run0 : Option (Grid 11) := box17503_8_gram1220_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1220_run0_eq : (box17503_8_gram1219_left.bind (run row17503Orientation.signs 4 0x9183918484a1a081)) = box17503_8_gram1220_run0 := by decide +kernel

private theorem box17503_8_gram1220_run : box17503_8_gram1219_left.bind (run row17503Orientation.signs 4 0x9183918484a1a081) = box17503_8_gram1220_run0 :=
  box17503_8_gram1220_run0_eq

private def box17503_8_gram1220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1220_run0 0 0 8 10 (-33989491680532) false).map Grid.toRows)
private def box17503_8_gram1220_left : Option (Grid 11) := box17503_8_gram1220_leftRows.map Grid.ofRows
private theorem box17503_8_gram1220_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1220_run0 0 0 8 10 (-33989491680532) false = box17503_8_gram1220_left := by decide +kernel

private def box17503_8_gram1220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1220_run0 0 0 8 10 (-33989491680532) true).map Grid.toRows)
private def box17503_8_gram1220_right : Option (Grid 11) := box17503_8_gram1220_rightRows.map Grid.ofRows
private theorem box17503_8_gram1220_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1220_run0 0 0 8 10 (-33989491680532) true = box17503_8_gram1220_right := by decide +kernel

private def box17503_8_gram1221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1220_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28587a182a087a575a1a25175a851a887a3a381))).map Grid.toRows)
private def box17503_8_gram1221_run0 : Option (Grid 11) := box17503_8_gram1221_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1221_run0_eq : (box17503_8_gram1220_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28587a182a087a575a1a25175a851a887a3a381)) = box17503_8_gram1221_run0 := by decide +kernel

private def box17503_8_gram1221_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1221_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28587a1))).map Grid.toRows)
private def box17503_8_gram1221_run8 : Option (Grid 11) := box17503_8_gram1221_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1221_run8_eq : (box17503_8_gram1221_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28587a1)) = box17503_8_gram1221_run8 := by decide +kernel

private def box17503_8_gram1221_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1221_run8.bind (run row17503Orientation.signs 2 0xa28582a0))).map Grid.toRows)
private def box17503_8_gram1221_run16 : Option (Grid 11) := box17503_8_gram1221_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1221_run16_eq : (box17503_8_gram1221_run8.bind (run row17503Orientation.signs 2 0xa28582a0)) = box17503_8_gram1221_run16 := by decide +kernel

private theorem box17503_8_gram1221_run : box17503_8_gram1220_left.bind (run row17503Orientation.signs 18 0xa28582a0a28582a0a28582a0a28582a0a28587a182a087a575a1a25175a851a887a3a381) = box17503_8_gram1221_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa28582a0a28582a0a28582a0a28582a0a28587a182a087a575a1a25175a851a887a3a381 box17503_8_gram1221_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa28582a0a28582a0a28582a0a28582a0a28587a1 box17503_8_gram1221_run8_eq (box17503_8_gram1221_run16_eq))

private def box17503_8_gram1221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1221_run16 0 0 1 8 (161374410411196) false).map Grid.toRows)
private def box17503_8_gram1221_left : Option (Grid 11) := box17503_8_gram1221_leftRows.map Grid.ofRows
private theorem box17503_8_gram1221_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1221_run16 0 0 1 8 (161374410411196) false = box17503_8_gram1221_left := by decide +kernel

private def box17503_8_gram1221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1221_run16 0 0 1 8 (161374410411196) true).map Grid.toRows)
private def box17503_8_gram1221_right : Option (Grid 11) := box17503_8_gram1221_rightRows.map Grid.ofRows
private theorem box17503_8_gram1221_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1221_run16 0 0 1 8 (161374410411196) true = box17503_8_gram1221_right := by decide +kernel

private def box17503_8_gram1222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1221_left.bind (run row17503Orientation.signs 8 0x92769285954354a1978193814381725184a082a021a075a853a851a8918387a1a3819381a08140818031))).map Grid.toRows)
private def box17503_8_gram1222_run0 : Option (Grid 11) := box17503_8_gram1222_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1222_run0_eq : (box17503_8_gram1221_left.bind (run row17503Orientation.signs 8 0x92769285954354a1978193814381725184a082a021a075a853a851a8918387a1a3819381a08140818031)) = box17503_8_gram1222_run0 := by decide +kernel

private def box17503_8_gram1222_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1222_run0.bind (run row17503Orientation.signs 8 0x92769285954354a1978193814381725184a082a021a075a853a8))).map Grid.toRows)
private def box17503_8_gram1222_run8 : Option (Grid 11) := box17503_8_gram1222_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1222_run8_eq : (box17503_8_gram1222_run0.bind (run row17503Orientation.signs 8 0x92769285954354a1978193814381725184a082a021a075a853a8)) = box17503_8_gram1222_run8 := by decide +kernel

private def box17503_8_gram1222_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1222_run8.bind (run row17503Orientation.signs 5 0x92769285954354a19781))).map Grid.toRows)
private def box17503_8_gram1222_run16 : Option (Grid 11) := box17503_8_gram1222_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1222_run16_eq : (box17503_8_gram1222_run8.bind (run row17503Orientation.signs 5 0x92769285954354a19781)) = box17503_8_gram1222_run16 := by decide +kernel

private theorem box17503_8_gram1222_run : box17503_8_gram1221_left.bind (run row17503Orientation.signs 21 0x92769285954354a1978193814381725184a082a021a075a853a851a8918387a1a3819381a08140818031) = box17503_8_gram1222_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x92769285954354a1978193814381725184a082a021a075a853a851a8918387a1a3819381a08140818031 box17503_8_gram1222_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x92769285954354a1978193814381725184a082a021a075a853a8 box17503_8_gram1222_run8_eq (box17503_8_gram1222_run16_eq))

def box17503_8_gram1222 : Tree 11 := .close 21 0x92769285954354a1978193814381725184a082a021a075a853a851a8918387a1a3819381a08140818031
private theorem box17503_8_gram1222_checked : box17503_8_gram1222.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1221_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1222_run (by decide +kernel)

private def box17503_8_gram1223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1221_right.bind (run row17503Orientation.signs 8 0x97627251972121a772969276a2859285954354a1978193814381725182a021a053a851a8a2859184918384a1a3819381a081803182a0))).map Grid.toRows)
private def box17503_8_gram1223_run0 : Option (Grid 11) := box17503_8_gram1223_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1223_run0_eq : (box17503_8_gram1221_right.bind (run row17503Orientation.signs 8 0x97627251972121a772969276a2859285954354a1978193814381725182a021a053a851a8a2859184918384a1a3819381a081803182a0)) = box17503_8_gram1223_run0 := by decide +kernel

private def box17503_8_gram1223_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1223_run0.bind (run row17503Orientation.signs 8 0x97627251972121a772969276a2859285954354a1978193814381725182a021a053a851a8a285))).map Grid.toRows)
private def box17503_8_gram1223_run8 : Option (Grid 11) := box17503_8_gram1223_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1223_run8_eq : (box17503_8_gram1223_run0.bind (run row17503Orientation.signs 8 0x97627251972121a772969276a2859285954354a1978193814381725182a021a053a851a8a285)) = box17503_8_gram1223_run8 := by decide +kernel

private def box17503_8_gram1223_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1223_run8.bind (run row17503Orientation.signs 8 0x97627251972121a772969276a2859285954354a19781))).map Grid.toRows)
private def box17503_8_gram1223_run16 : Option (Grid 11) := box17503_8_gram1223_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1223_run16_eq : (box17503_8_gram1223_run8.bind (run row17503Orientation.signs 8 0x97627251972121a772969276a2859285954354a19781)) = box17503_8_gram1223_run16 := by decide +kernel

private def box17503_8_gram1223_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1223_run16.bind (run row17503Orientation.signs 3 0x976272519721))).map Grid.toRows)
private def box17503_8_gram1223_run24 : Option (Grid 11) := box17503_8_gram1223_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1223_run24_eq : (box17503_8_gram1223_run16.bind (run row17503Orientation.signs 3 0x976272519721)) = box17503_8_gram1223_run24 := by decide +kernel

private theorem box17503_8_gram1223_run : box17503_8_gram1221_right.bind (run row17503Orientation.signs 27 0x97627251972121a772969276a2859285954354a1978193814381725182a021a053a851a8a2859184918384a1a3819381a081803182a0) = box17503_8_gram1223_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x97627251972121a772969276a2859285954354a1978193814381725182a021a053a851a8a2859184918384a1a3819381a081803182a0 box17503_8_gram1223_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x97627251972121a772969276a2859285954354a1978193814381725182a021a053a851a8a285 box17503_8_gram1223_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x97627251972121a772969276a2859285954354a19781 box17503_8_gram1223_run16_eq (box17503_8_gram1223_run24_eq)))

def box17503_8_gram1223 : Tree 11 := .close 27 0x97627251972121a772969276a2859285954354a1978193814381725182a021a053a851a8a2859184918384a1a3819381a081803182a0
private theorem box17503_8_gram1223_checked : box17503_8_gram1223.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1221_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1223_run (by decide +kernel)

def box17503_8_gram1221 : Tree 11 := .split 18 0xa28582a0a28582a0a28582a0a28582a0a28587a182a087a575a1a25175a851a887a3a381 1 8 (161374410411196) box17503_8_gram1222 box17503_8_gram1223
private theorem box17503_8_gram1221_checked : box17503_8_gram1221.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1220_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1221_run box17503_8_gram1221_left_eq box17503_8_gram1221_right_eq box17503_8_gram1222_checked box17503_8_gram1223_checked

private def box17503_8_gram1224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1220_right.bind (run row17503Orientation.signs 8 0x4298a285924382a032404298a28592a182a0a28582a042a021a09276a285728582a0a28582a032a8a28582a0a285a94182a0a285918340a19781938182a075a8a087918387a187a575a154a193814381a25151a8918484a1a081))).map Grid.toRows)
private def box17503_8_gram1224_run0 : Option (Grid 11) := box17503_8_gram1224_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1224_run0_eq : (box17503_8_gram1220_right.bind (run row17503Orientation.signs 8 0x4298a285924382a032404298a28592a182a0a28582a042a021a09276a285728582a0a28582a032a8a28582a0a285a94182a0a285918340a19781938182a075a8a087918387a187a575a154a193814381a25151a8918484a1a081)) = box17503_8_gram1224_run0 := by decide +kernel

private def box17503_8_gram1224_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1224_run0.bind (run row17503Orientation.signs 8 0x4298a285924382a032404298a28592a182a0a28582a042a021a09276a285728582a0a28582a032a8a28582a0a285a94182a0a285918340a19781938182a075a8a087918387a187a575a1))).map Grid.toRows)
private def box17503_8_gram1224_run8 : Option (Grid 11) := box17503_8_gram1224_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1224_run8_eq : (box17503_8_gram1224_run0.bind (run row17503Orientation.signs 8 0x4298a285924382a032404298a28592a182a0a28582a042a021a09276a285728582a0a28582a032a8a28582a0a285a94182a0a285918340a19781938182a075a8a087918387a187a575a1)) = box17503_8_gram1224_run8 := by decide +kernel

private def box17503_8_gram1224_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1224_run8.bind (run row17503Orientation.signs 8 0x4298a285924382a032404298a28592a182a0a28582a042a021a09276a285728582a0a28582a032a8a28582a0a285a94182a0a285918340a19781))).map Grid.toRows)
private def box17503_8_gram1224_run16 : Option (Grid 11) := box17503_8_gram1224_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1224_run16_eq : (box17503_8_gram1224_run8.bind (run row17503Orientation.signs 8 0x4298a285924382a032404298a28592a182a0a28582a042a021a09276a285728582a0a28582a032a8a28582a0a285a94182a0a285918340a19781)) = box17503_8_gram1224_run16 := by decide +kernel

private def box17503_8_gram1224_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1224_run16.bind (run row17503Orientation.signs 8 0x4298a285924382a032404298a28592a182a0a28582a042a021a09276a285728582a0a28582a032a8a285))).map Grid.toRows)
private def box17503_8_gram1224_run24 : Option (Grid 11) := box17503_8_gram1224_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1224_run24_eq : (box17503_8_gram1224_run16.bind (run row17503Orientation.signs 8 0x4298a285924382a032404298a28592a182a0a28582a042a021a09276a285728582a0a28582a032a8a285)) = box17503_8_gram1224_run24 := by decide +kernel

private def box17503_8_gram1224_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1224_run24.bind (run row17503Orientation.signs 8 0x4298a285924382a032404298a28592a182a0a28582a042a021a0))).map Grid.toRows)
private def box17503_8_gram1224_run32 : Option (Grid 11) := box17503_8_gram1224_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1224_run32_eq : (box17503_8_gram1224_run24.bind (run row17503Orientation.signs 8 0x4298a285924382a032404298a28592a182a0a28582a042a021a0)) = box17503_8_gram1224_run32 := by decide +kernel

private def box17503_8_gram1224_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1224_run32.bind (run row17503Orientation.signs 5 0x4298a285924382a03240))).map Grid.toRows)
private def box17503_8_gram1224_run40 : Option (Grid 11) := box17503_8_gram1224_run40Rows.map Grid.ofRows
private theorem box17503_8_gram1224_run40_eq : (box17503_8_gram1224_run32.bind (run row17503Orientation.signs 5 0x4298a285924382a03240)) = box17503_8_gram1224_run40 := by decide +kernel

private theorem box17503_8_gram1224_run : box17503_8_gram1220_right.bind (run row17503Orientation.signs 45 0x4298a285924382a032404298a28592a182a0a28582a042a021a09276a285728582a0a28582a032a8a28582a0a285a94182a0a285918340a19781938182a075a8a087918387a187a575a154a193814381a25151a8918484a1a081) = box17503_8_gram1224_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x4298a285924382a032404298a28592a182a0a28582a042a021a09276a285728582a0a28582a032a8a28582a0a285a94182a0a285918340a19781938182a075a8a087918387a187a575a154a193814381a25151a8918484a1a081 box17503_8_gram1224_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x4298a285924382a032404298a28592a182a0a28582a042a021a09276a285728582a0a28582a032a8a28582a0a285a94182a0a285918340a19781938182a075a8a087918387a187a575a1 box17503_8_gram1224_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x4298a285924382a032404298a28592a182a0a28582a042a021a09276a285728582a0a28582a032a8a28582a0a285a94182a0a285918340a19781 box17503_8_gram1224_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x4298a285924382a032404298a28592a182a0a28582a042a021a09276a285728582a0a28582a032a8a285 box17503_8_gram1224_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x4298a285924382a032404298a28592a182a0a28582a042a021a0 box17503_8_gram1224_run32_eq (box17503_8_gram1224_run40_eq)))))

private def box17503_8_gram1224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1224_run40 0 0 1 8 (161374410411196) false).map Grid.toRows)
private def box17503_8_gram1224_left : Option (Grid 11) := box17503_8_gram1224_leftRows.map Grid.ofRows
private theorem box17503_8_gram1224_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1224_run40 0 0 1 8 (161374410411196) false = box17503_8_gram1224_left := by decide +kernel

private def box17503_8_gram1224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1224_run40 0 0 1 8 (161374410411196) true).map Grid.toRows)
private def box17503_8_gram1224_right : Option (Grid 11) := box17503_8_gram1224_rightRows.map Grid.ofRows
private theorem box17503_8_gram1224_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1224_run40 0 0 1 8 (161374410411196) true = box17503_8_gram1224_right := by decide +kernel

private def box17503_8_gram1225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1224_left.bind (run row17503Orientation.signs 8 0x542050a8429882a7a08772969276a2857285924387a184a142a140a1978193814381a081803182a021a03240))).map Grid.toRows)
private def box17503_8_gram1225_run0 : Option (Grid 11) := box17503_8_gram1225_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1225_run0_eq : (box17503_8_gram1224_left.bind (run row17503Orientation.signs 8 0x542050a8429882a7a08772969276a2857285924387a184a142a140a1978193814381a081803182a021a03240)) = box17503_8_gram1225_run0 := by decide +kernel

private def box17503_8_gram1225_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1225_run0.bind (run row17503Orientation.signs 8 0x542050a8429882a7a08772969276a2857285924387a184a142a140a1))).map Grid.toRows)
private def box17503_8_gram1225_run8 : Option (Grid 11) := box17503_8_gram1225_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1225_run8_eq : (box17503_8_gram1225_run0.bind (run row17503Orientation.signs 8 0x542050a8429882a7a08772969276a2857285924387a184a142a140a1)) = box17503_8_gram1225_run8 := by decide +kernel

private def box17503_8_gram1225_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1225_run8.bind (run row17503Orientation.signs 6 0x542050a8429882a7a0877296))).map Grid.toRows)
private def box17503_8_gram1225_run16 : Option (Grid 11) := box17503_8_gram1225_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1225_run16_eq : (box17503_8_gram1225_run8.bind (run row17503Orientation.signs 6 0x542050a8429882a7a0877296)) = box17503_8_gram1225_run16 := by decide +kernel

private theorem box17503_8_gram1225_run : box17503_8_gram1224_left.bind (run row17503Orientation.signs 22 0x542050a8429882a7a08772969276a2857285924387a184a142a140a1978193814381a081803182a021a03240) = box17503_8_gram1225_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x542050a8429882a7a08772969276a2857285924387a184a142a140a1978193814381a081803182a021a03240 box17503_8_gram1225_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x542050a8429882a7a08772969276a2857285924387a184a142a140a1 box17503_8_gram1225_run8_eq (box17503_8_gram1225_run16_eq))

def box17503_8_gram1225 : Tree 11 := .close 22 0x542050a8429882a7a08772969276a2857285924387a184a142a140a1978193814381a081803182a021a03240
private theorem box17503_8_gram1225_checked : box17503_8_gram1225.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1224_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1225_run (by decide +kernel)

private def box17503_8_gram1226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1224_right.bind (run row17503Orientation.signs 8 0x21a44293938121a03240429892769184918384a1978193814381))).map Grid.toRows)
private def box17503_8_gram1226_run0 : Option (Grid 11) := box17503_8_gram1226_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1226_run0_eq : (box17503_8_gram1224_right.bind (run row17503Orientation.signs 8 0x21a44293938121a03240429892769184918384a1978193814381)) = box17503_8_gram1226_run0 := by decide +kernel

private def box17503_8_gram1226_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1226_run0.bind (run row17503Orientation.signs 5 0x21a44293938121a03240))).map Grid.toRows)
private def box17503_8_gram1226_run8 : Option (Grid 11) := box17503_8_gram1226_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1226_run8_eq : (box17503_8_gram1226_run0.bind (run row17503Orientation.signs 5 0x21a44293938121a03240)) = box17503_8_gram1226_run8 := by decide +kernel

private theorem box17503_8_gram1226_run : box17503_8_gram1224_right.bind (run row17503Orientation.signs 13 0x21a44293938121a03240429892769184918384a1978193814381) = box17503_8_gram1226_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x21a44293938121a03240429892769184918384a1978193814381 box17503_8_gram1226_run0_eq (box17503_8_gram1226_run8_eq)

def box17503_8_gram1226 : Tree 11 := .close 13 0x21a44293938121a03240429892769184918384a1978193814381
private theorem box17503_8_gram1226_checked : box17503_8_gram1226.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1224_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1226_run (by decide +kernel)

def box17503_8_gram1224 : Tree 11 := .split 45 0x4298a285924382a032404298a28592a182a0a28582a042a021a09276a285728582a0a28582a032a8a28582a0a285a94182a0a285918340a19781938182a075a8a087918387a187a575a154a193814381a25151a8918484a1a081 1 8 (161374410411196) box17503_8_gram1225 box17503_8_gram1226
private theorem box17503_8_gram1224_checked : box17503_8_gram1224.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1220_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1224_run box17503_8_gram1224_left_eq box17503_8_gram1224_right_eq box17503_8_gram1225_checked box17503_8_gram1226_checked

def box17503_8_gram1220 : Tree 11 := .split 4 0x9183918484a1a081 8 10 (-33989491680532) box17503_8_gram1221 box17503_8_gram1224
private theorem box17503_8_gram1220_checked : box17503_8_gram1220.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1219_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1220_run box17503_8_gram1220_left_eq box17503_8_gram1220_right_eq box17503_8_gram1221_checked box17503_8_gram1224_checked

private def box17503_8_gram1227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1219_right.bind (run row17503Orientation.signs 4 0x9031938191a4a041))).map Grid.toRows)
private def box17503_8_gram1227_run0 : Option (Grid 11) := box17503_8_gram1227_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1227_run0_eq : (box17503_8_gram1219_right.bind (run row17503Orientation.signs 4 0x9031938191a4a041)) = box17503_8_gram1227_run0 := by decide +kernel

private theorem box17503_8_gram1227_run : box17503_8_gram1219_right.bind (run row17503Orientation.signs 4 0x9031938191a4a041) = box17503_8_gram1227_run0 :=
  box17503_8_gram1227_run0_eq

private def box17503_8_gram1227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1227_run0 0 0 8 10 (-33989491680532) false).map Grid.toRows)
private def box17503_8_gram1227_left : Option (Grid 11) := box17503_8_gram1227_leftRows.map Grid.ofRows
private theorem box17503_8_gram1227_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1227_run0 0 0 8 10 (-33989491680532) false = box17503_8_gram1227_left := by decide +kernel

private def box17503_8_gram1227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1227_run0 0 0 8 10 (-33989491680532) true).map Grid.toRows)
private def box17503_8_gram1227_right : Option (Grid 11) := box17503_8_gram1227_rightRows.map Grid.ofRows
private theorem box17503_8_gram1227_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1227_run0 0 0 8 10 (-33989491680532) true = box17503_8_gram1227_right := by decide +kernel

private def box17503_8_gram1228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1227_left.bind (run row17503Orientation.signs 2 0xa25151a8))).map Grid.toRows)
private def box17503_8_gram1228_run0 : Option (Grid 11) := box17503_8_gram1228_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1228_run0_eq : (box17503_8_gram1227_left.bind (run row17503Orientation.signs 2 0xa25151a8)) = box17503_8_gram1228_run0 := by decide +kernel

private theorem box17503_8_gram1228_run : box17503_8_gram1227_left.bind (run row17503Orientation.signs 2 0xa25151a8) = box17503_8_gram1228_run0 :=
  box17503_8_gram1228_run0_eq

private def box17503_8_gram1228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1228_run0 0 0 1 8 (161374410411196) false).map Grid.toRows)
private def box17503_8_gram1228_left : Option (Grid 11) := box17503_8_gram1228_leftRows.map Grid.ofRows
private theorem box17503_8_gram1228_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1228_run0 0 0 1 8 (161374410411196) false = box17503_8_gram1228_left := by decide +kernel

private def box17503_8_gram1228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1228_run0 0 0 1 8 (161374410411196) true).map Grid.toRows)
private def box17503_8_gram1228_right : Option (Grid 11) := box17503_8_gram1228_rightRows.map Grid.ofRows
private theorem box17503_8_gram1228_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1228_run0 0 0 1 8 (161374410411196) true = box17503_8_gram1228_right := by decide +kernel

private def box17503_8_gram1229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1228_left.bind (run row17503Orientation.signs 8 0x8094905292859543938182a0a285918354a1438182a053a851a850a8918484a140a1a381a0818031))).map Grid.toRows)
private def box17503_8_gram1229_run0 : Option (Grid 11) := box17503_8_gram1229_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1229_run0_eq : (box17503_8_gram1228_left.bind (run row17503Orientation.signs 8 0x8094905292859543938182a0a285918354a1438182a053a851a850a8918484a140a1a381a0818031)) = box17503_8_gram1229_run0 := by decide +kernel

private def box17503_8_gram1229_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1229_run0.bind (run row17503Orientation.signs 8 0x8094905292859543938182a0a285918354a1438182a053a8))).map Grid.toRows)
private def box17503_8_gram1229_run8 : Option (Grid 11) := box17503_8_gram1229_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1229_run8_eq : (box17503_8_gram1229_run0.bind (run row17503Orientation.signs 8 0x8094905292859543938182a0a285918354a1438182a053a8)) = box17503_8_gram1229_run8 := by decide +kernel

private def box17503_8_gram1229_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1229_run8.bind (run row17503Orientation.signs 4 0x8094905292859543))).map Grid.toRows)
private def box17503_8_gram1229_run16 : Option (Grid 11) := box17503_8_gram1229_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1229_run16_eq : (box17503_8_gram1229_run8.bind (run row17503Orientation.signs 4 0x8094905292859543)) = box17503_8_gram1229_run16 := by decide +kernel

private theorem box17503_8_gram1229_run : box17503_8_gram1228_left.bind (run row17503Orientation.signs 20 0x8094905292859543938182a0a285918354a1438182a053a851a850a8918484a140a1a381a0818031) = box17503_8_gram1229_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x8094905292859543938182a0a285918354a1438182a053a851a850a8918484a140a1a381a0818031 box17503_8_gram1229_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x8094905292859543938182a0a285918354a1438182a053a8 box17503_8_gram1229_run8_eq (box17503_8_gram1229_run16_eq))

def box17503_8_gram1229 : Tree 11 := .close 20 0x8094905292859543938182a0a285918354a1438182a053a851a850a8918484a140a1a381a0818031
private theorem box17503_8_gram1229_checked : box17503_8_gram1229.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1228_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1229_run (by decide +kernel)

private def box17503_8_gram1230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1228_right.bind (run row17503Orientation.signs 8 0x409890529285954382a093a8a28554a143814081a94182a053a851a850a89184918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_8_gram1230_run0 : Option (Grid 11) := box17503_8_gram1230_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1230_run0_eq : (box17503_8_gram1228_right.bind (run row17503Orientation.signs 8 0x409890529285954382a093a8a28554a143814081a94182a053a851a850a89184918384a1a3819381a0818031)) = box17503_8_gram1230_run0 := by decide +kernel

private def box17503_8_gram1230_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1230_run0.bind (run row17503Orientation.signs 8 0x409890529285954382a093a8a28554a143814081a94182a053a851a8))).map Grid.toRows)
private def box17503_8_gram1230_run8 : Option (Grid 11) := box17503_8_gram1230_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1230_run8_eq : (box17503_8_gram1230_run0.bind (run row17503Orientation.signs 8 0x409890529285954382a093a8a28554a143814081a94182a053a851a8)) = box17503_8_gram1230_run8 := by decide +kernel

private def box17503_8_gram1230_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1230_run8.bind (run row17503Orientation.signs 6 0x409890529285954382a093a8))).map Grid.toRows)
private def box17503_8_gram1230_run16 : Option (Grid 11) := box17503_8_gram1230_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1230_run16_eq : (box17503_8_gram1230_run8.bind (run row17503Orientation.signs 6 0x409890529285954382a093a8)) = box17503_8_gram1230_run16 := by decide +kernel

private theorem box17503_8_gram1230_run : box17503_8_gram1228_right.bind (run row17503Orientation.signs 22 0x409890529285954382a093a8a28554a143814081a94182a053a851a850a89184918384a1a3819381a0818031) = box17503_8_gram1230_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x409890529285954382a093a8a28554a143814081a94182a053a851a850a89184918384a1a3819381a0818031 box17503_8_gram1230_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x409890529285954382a093a8a28554a143814081a94182a053a851a8 box17503_8_gram1230_run8_eq (box17503_8_gram1230_run16_eq))

def box17503_8_gram1230 : Tree 11 := .close 22 0x409890529285954382a093a8a28554a143814081a94182a053a851a850a89184918384a1a3819381a0818031
private theorem box17503_8_gram1230_checked : box17503_8_gram1230.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1228_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1230_run (by decide +kernel)

def box17503_8_gram1228 : Tree 11 := .split 2 0xa25151a8 1 8 (161374410411196) box17503_8_gram1229 box17503_8_gram1230
private theorem box17503_8_gram1228_checked : box17503_8_gram1228.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1227_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1228_run box17503_8_gram1228_left_eq box17503_8_gram1228_right_eq box17503_8_gram1229_checked box17503_8_gram1230_checked

private def box17503_8_gram1231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1227_right.bind (run row17503Orientation.signs 2 0xa25151a8))).map Grid.toRows)
private def box17503_8_gram1231_run0 : Option (Grid 11) := box17503_8_gram1231_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1231_run0_eq : (box17503_8_gram1227_right.bind (run row17503Orientation.signs 2 0xa25151a8)) = box17503_8_gram1231_run0 := by decide +kernel

private theorem box17503_8_gram1231_run : box17503_8_gram1227_right.bind (run row17503Orientation.signs 2 0xa25151a8) = box17503_8_gram1231_run0 :=
  box17503_8_gram1231_run0_eq

private def box17503_8_gram1231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1231_run0 0 0 1 8 (161374410411196) false).map Grid.toRows)
private def box17503_8_gram1231_left : Option (Grid 11) := box17503_8_gram1231_leftRows.map Grid.ofRows
private theorem box17503_8_gram1231_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1231_run0 0 0 1 8 (161374410411196) false = box17503_8_gram1231_left := by decide +kernel

private def box17503_8_gram1231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1231_run0 0 0 1 8 (161374410411196) true).map Grid.toRows)
private def box17503_8_gram1231_right : Option (Grid 11) := box17503_8_gram1231_rightRows.map Grid.ofRows
private theorem box17503_8_gram1231_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1231_run0 0 0 1 8 (161374410411196) true = box17503_8_gram1231_right := by decide +kernel

private def box17503_8_gram1232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1231_left.bind (run row17503Orientation.signs 8 0x40989076607297624081725184a021a07296a28592859781408182a075a870a8a285954387a154a19381438182a053a851a8918487a3918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_8_gram1232_run0 : Option (Grid 11) := box17503_8_gram1232_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1232_run0_eq : (box17503_8_gram1231_left.bind (run row17503Orientation.signs 8 0x40989076607297624081725184a021a07296a28592859781408182a075a870a8a285954387a154a19381438182a053a851a8918487a3918384a1a3819381a0818031)) = box17503_8_gram1232_run0 := by decide +kernel

private def box17503_8_gram1232_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1232_run0.bind (run row17503Orientation.signs 8 0x40989076607297624081725184a021a07296a28592859781408182a075a870a8a285954387a154a19381438182a053a851a8))).map Grid.toRows)
private def box17503_8_gram1232_run8 : Option (Grid 11) := box17503_8_gram1232_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1232_run8_eq : (box17503_8_gram1232_run0.bind (run row17503Orientation.signs 8 0x40989076607297624081725184a021a07296a28592859781408182a075a870a8a285954387a154a19381438182a053a851a8)) = box17503_8_gram1232_run8 := by decide +kernel

private def box17503_8_gram1232_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1232_run8.bind (run row17503Orientation.signs 8 0x40989076607297624081725184a021a07296a28592859781408182a075a870a8a285))).map Grid.toRows)
private def box17503_8_gram1232_run16 : Option (Grid 11) := box17503_8_gram1232_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1232_run16_eq : (box17503_8_gram1232_run8.bind (run row17503Orientation.signs 8 0x40989076607297624081725184a021a07296a28592859781408182a075a870a8a285)) = box17503_8_gram1232_run16 := by decide +kernel

private def box17503_8_gram1232_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1232_run16.bind (run row17503Orientation.signs 8 0x40989076607297624081725184a021a07296))).map Grid.toRows)
private def box17503_8_gram1232_run24 : Option (Grid 11) := box17503_8_gram1232_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1232_run24_eq : (box17503_8_gram1232_run16.bind (run row17503Orientation.signs 8 0x40989076607297624081725184a021a07296)) = box17503_8_gram1232_run24 := by decide +kernel

private def box17503_8_gram1232_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1232_run24.bind (run row17503Orientation.signs 1 0x4098))).map Grid.toRows)
private def box17503_8_gram1232_run32 : Option (Grid 11) := box17503_8_gram1232_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1232_run32_eq : (box17503_8_gram1232_run24.bind (run row17503Orientation.signs 1 0x4098)) = box17503_8_gram1232_run32 := by decide +kernel

private theorem box17503_8_gram1232_run : box17503_8_gram1231_left.bind (run row17503Orientation.signs 33 0x40989076607297624081725184a021a07296a28592859781408182a075a870a8a285954387a154a19381438182a053a851a8918487a3918384a1a3819381a0818031) = box17503_8_gram1232_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x40989076607297624081725184a021a07296a28592859781408182a075a870a8a285954387a154a19381438182a053a851a8918487a3918384a1a3819381a0818031 box17503_8_gram1232_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x40989076607297624081725184a021a07296a28592859781408182a075a870a8a285954387a154a19381438182a053a851a8 box17503_8_gram1232_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x40989076607297624081725184a021a07296a28592859781408182a075a870a8a285 box17503_8_gram1232_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x40989076607297624081725184a021a07296 box17503_8_gram1232_run24_eq (box17503_8_gram1232_run32_eq))))

def box17503_8_gram1232 : Tree 11 := .close 33 0x40989076607297624081725184a021a07296a28592859781408182a075a870a8a285954387a154a19381438182a053a851a8918487a3918384a1a3819381a0818031
private theorem box17503_8_gram1232_checked : box17503_8_gram1232.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1231_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1232_run (by decide +kernel)

private def box17503_8_gram1233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1231_right.bind (run row17503Orientation.signs 8 0x84104098905292a8a2859285a94182a0a2859183954382a093a8a28554a143814081a94182a053a851a850a89184918384a1a381a0818031))).map Grid.toRows)
private def box17503_8_gram1233_run0 : Option (Grid 11) := box17503_8_gram1233_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1233_run0_eq : (box17503_8_gram1231_right.bind (run row17503Orientation.signs 8 0x84104098905292a8a2859285a94182a0a2859183954382a093a8a28554a143814081a94182a053a851a850a89184918384a1a381a0818031)) = box17503_8_gram1233_run0 := by decide +kernel

private def box17503_8_gram1233_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1233_run0.bind (run row17503Orientation.signs 8 0x84104098905292a8a2859285a94182a0a2859183954382a093a8a28554a143814081a94182a053a8))).map Grid.toRows)
private def box17503_8_gram1233_run8 : Option (Grid 11) := box17503_8_gram1233_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1233_run8_eq : (box17503_8_gram1233_run0.bind (run row17503Orientation.signs 8 0x84104098905292a8a2859285a94182a0a2859183954382a093a8a28554a143814081a94182a053a8)) = box17503_8_gram1233_run8 := by decide +kernel

private def box17503_8_gram1233_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1233_run8.bind (run row17503Orientation.signs 8 0x84104098905292a8a2859285a94182a0a2859183954382a0))).map Grid.toRows)
private def box17503_8_gram1233_run16 : Option (Grid 11) := box17503_8_gram1233_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1233_run16_eq : (box17503_8_gram1233_run8.bind (run row17503Orientation.signs 8 0x84104098905292a8a2859285a94182a0a2859183954382a0)) = box17503_8_gram1233_run16 := by decide +kernel

private def box17503_8_gram1233_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1233_run16.bind (run row17503Orientation.signs 4 0x84104098905292a8))).map Grid.toRows)
private def box17503_8_gram1233_run24 : Option (Grid 11) := box17503_8_gram1233_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1233_run24_eq : (box17503_8_gram1233_run16.bind (run row17503Orientation.signs 4 0x84104098905292a8)) = box17503_8_gram1233_run24 := by decide +kernel

private theorem box17503_8_gram1233_run : box17503_8_gram1231_right.bind (run row17503Orientation.signs 28 0x84104098905292a8a2859285a94182a0a2859183954382a093a8a28554a143814081a94182a053a851a850a89184918384a1a381a0818031) = box17503_8_gram1233_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x84104098905292a8a2859285a94182a0a2859183954382a093a8a28554a143814081a94182a053a851a850a89184918384a1a381a0818031 box17503_8_gram1233_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x84104098905292a8a2859285a94182a0a2859183954382a093a8a28554a143814081a94182a053a8 box17503_8_gram1233_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x84104098905292a8a2859285a94182a0a2859183954382a0 box17503_8_gram1233_run16_eq (box17503_8_gram1233_run24_eq)))

def box17503_8_gram1233 : Tree 11 := .close 28 0x84104098905292a8a2859285a94182a0a2859183954382a093a8a28554a143814081a94182a053a851a850a89184918384a1a381a0818031
private theorem box17503_8_gram1233_checked : box17503_8_gram1233.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1231_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1233_run (by decide +kernel)

def box17503_8_gram1231 : Tree 11 := .split 2 0xa25151a8 1 8 (161374410411196) box17503_8_gram1232 box17503_8_gram1233
private theorem box17503_8_gram1231_checked : box17503_8_gram1231.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1227_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1231_run box17503_8_gram1231_left_eq box17503_8_gram1231_right_eq box17503_8_gram1232_checked box17503_8_gram1233_checked

def box17503_8_gram1227 : Tree 11 := .split 4 0x9031938191a4a041 8 10 (-33989491680532) box17503_8_gram1228 box17503_8_gram1231
private theorem box17503_8_gram1227_checked : box17503_8_gram1227.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1219_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1227_run box17503_8_gram1227_left_eq box17503_8_gram1227_right_eq box17503_8_gram1228_checked box17503_8_gram1231_checked

def box17503_8_gram1219 : Tree 11 := .split 2 0xa0838031 1 10 (134972278045933) box17503_8_gram1220 box17503_8_gram1227
theorem box17503_8_gram1219_checked : box17503_8_gram1219.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1218_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1219_run box17503_8_gram1219_left_eq box17503_8_gram1219_right_eq box17503_8_gram1220_checked box17503_8_gram1227_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
