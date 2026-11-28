module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.Bounds

/-! # Gram checks for row 17503 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_4_gram1112_run : box17503_4_gram1111_left.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram1111_left :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram1111_left

private def box17503_4_gram1112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1111_left 0 0 1 8 (171556306646228) false).map Grid.toRows)
private def box17503_4_gram1112_left : Option (Grid 11) := box17503_4_gram1112_leftRows.map Grid.ofRows
private theorem box17503_4_gram1112_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1111_left 0 0 1 8 (171556306646228) false = box17503_4_gram1112_left := by decide +kernel

private def box17503_4_gram1112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1111_left 0 0 1 8 (171556306646228) true).map Grid.toRows)
private def box17503_4_gram1112_right : Option (Grid 11) := box17503_4_gram1112_rightRows.map Grid.ofRows
private theorem box17503_4_gram1112_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1111_left 0 0 1 8 (171556306646228) true = box17503_4_gram1112_right := by decide +kernel

private def box17503_4_gram1113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1112_left.bind (run row17503Orientation.signs 6 0x84a554a151a451a8a0838031))).map Grid.toRows)
private def box17503_4_gram1113_run0 : Option (Grid 11) := box17503_4_gram1113_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1113_run0_eq : (box17503_4_gram1112_left.bind (run row17503Orientation.signs 6 0x84a554a151a451a8a0838031)) = box17503_4_gram1113_run0 := by decide +kernel

private theorem box17503_4_gram1113_run : box17503_4_gram1112_left.bind (run row17503Orientation.signs 6 0x84a554a151a451a8a0838031) = box17503_4_gram1113_run0 :=
  box17503_4_gram1113_run0_eq

private def box17503_4_gram1113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1113_run0 0 0 1 10 (157919275764189) false).map Grid.toRows)
private def box17503_4_gram1113_left : Option (Grid 11) := box17503_4_gram1113_leftRows.map Grid.ofRows
private theorem box17503_4_gram1113_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1113_run0 0 0 1 10 (157919275764189) false = box17503_4_gram1113_left := by decide +kernel

private def box17503_4_gram1113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1113_run0 0 0 1 10 (157919275764189) true).map Grid.toRows)
private def box17503_4_gram1113_right : Option (Grid 11) := box17503_4_gram1113_rightRows.map Grid.ofRows
private theorem box17503_4_gram1113_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1113_run0 0 0 1 10 (157919275764189) true = box17503_4_gram1113_right := by decide +kernel

private def box17503_4_gram1114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1113_left.bind (run row17503Orientation.signs 4 0x9381918484a1a081))).map Grid.toRows)
private def box17503_4_gram1114_run0 : Option (Grid 11) := box17503_4_gram1114_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1114_run0_eq : (box17503_4_gram1113_left.bind (run row17503Orientation.signs 4 0x9381918484a1a081)) = box17503_4_gram1114_run0 := by decide +kernel

private theorem box17503_4_gram1114_run : box17503_4_gram1113_left.bind (run row17503Orientation.signs 4 0x9381918484a1a081) = box17503_4_gram1114_run0 :=
  box17503_4_gram1114_run0_eq

private def box17503_4_gram1114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1114_run0 0 0 8 10 (-29759997443729) false).map Grid.toRows)
private def box17503_4_gram1114_left : Option (Grid 11) := box17503_4_gram1114_leftRows.map Grid.ofRows
private theorem box17503_4_gram1114_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1114_run0 0 0 8 10 (-29759997443729) false = box17503_4_gram1114_left := by decide +kernel

private def box17503_4_gram1114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1114_run0 0 0 8 10 (-29759997443729) true).map Grid.toRows)
private def box17503_4_gram1114_right : Option (Grid 11) := box17503_4_gram1114_rightRows.map Grid.ofRows
private theorem box17503_4_gram1114_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1114_run0 0 0 8 10 (-29759997443729) true = box17503_4_gram1114_right := by decide +kernel

private def box17503_4_gram1115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1114_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a054a1a25153a851a8))).map Grid.toRows)
private def box17503_4_gram1115_run0 : Option (Grid 11) := box17503_4_gram1115_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1115_run0_eq : (box17503_4_gram1114_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a054a1a25153a851a8)) = box17503_4_gram1115_run0 := by decide +kernel

private def box17503_4_gram1115_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1115_run0.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0))).map Grid.toRows)
private def box17503_4_gram1115_run8 : Option (Grid 11) := box17503_4_gram1115_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1115_run8_eq : (box17503_4_gram1115_run0.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0)) = box17503_4_gram1115_run8 := by decide +kernel

private theorem box17503_4_gram1115_run : box17503_4_gram1114_left.bind (run row17503Orientation.signs 12 0xa28582a0a28582a0a28582a0a28582a054a1a25153a851a8) = box17503_4_gram1115_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa28582a0a28582a0a28582a0a28582a054a1a25153a851a8 box17503_4_gram1115_run0_eq (box17503_4_gram1115_run8_eq)

private def box17503_4_gram1115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1115_run8 0 0 1 8 (159150930339178) false).map Grid.toRows)
private def box17503_4_gram1115_left : Option (Grid 11) := box17503_4_gram1115_leftRows.map Grid.ofRows
private theorem box17503_4_gram1115_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1115_run8 0 0 1 8 (159150930339178) false = box17503_4_gram1115_left := by decide +kernel

private def box17503_4_gram1115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1115_run8 0 0 1 8 (159150930339178) true).map Grid.toRows)
private def box17503_4_gram1115_right : Option (Grid 11) := box17503_4_gram1115_rightRows.map Grid.ofRows
private theorem box17503_4_gram1115_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1115_run8 0 0 1 8 (159150930339178) true = box17503_4_gram1115_right := by decide +kernel

private def box17503_4_gram1116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1115_left.bind (run row17503Orientation.signs 8 0xa4212130321032a921a993a8a2984298a985a28592859183a9439543958254a193814381a94182a021a053a851a8928591849183954384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_4_gram1116_run0 : Option (Grid 11) := box17503_4_gram1116_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1116_run0_eq : (box17503_4_gram1115_left.bind (run row17503Orientation.signs 8 0xa4212130321032a921a993a8a2984298a985a28592859183a9439543958254a193814381a94182a021a053a851a8928591849183954384a1a38193814381a0818031)) = box17503_4_gram1116_run0 := by decide +kernel

private def box17503_4_gram1116_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1116_run0.bind (run row17503Orientation.signs 8 0xa4212130321032a921a993a8a2984298a985a28592859183a9439543958254a193814381a94182a021a053a851a892859184))).map Grid.toRows)
private def box17503_4_gram1116_run8 : Option (Grid 11) := box17503_4_gram1116_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1116_run8_eq : (box17503_4_gram1116_run0.bind (run row17503Orientation.signs 8 0xa4212130321032a921a993a8a2984298a985a28592859183a9439543958254a193814381a94182a021a053a851a892859184)) = box17503_4_gram1116_run8 := by decide +kernel

private def box17503_4_gram1116_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1116_run8.bind (run row17503Orientation.signs 8 0xa4212130321032a921a993a8a2984298a985a28592859183a9439543958254a19381))).map Grid.toRows)
private def box17503_4_gram1116_run16 : Option (Grid 11) := box17503_4_gram1116_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1116_run16_eq : (box17503_4_gram1116_run8.bind (run row17503Orientation.signs 8 0xa4212130321032a921a993a8a2984298a985a28592859183a9439543958254a19381)) = box17503_4_gram1116_run16 := by decide +kernel

private def box17503_4_gram1116_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1116_run16.bind (run row17503Orientation.signs 8 0xa4212130321032a921a993a8a2984298a985))).map Grid.toRows)
private def box17503_4_gram1116_run24 : Option (Grid 11) := box17503_4_gram1116_run24Rows.map Grid.ofRows
private theorem box17503_4_gram1116_run24_eq : (box17503_4_gram1116_run16.bind (run row17503Orientation.signs 8 0xa4212130321032a921a993a8a2984298a985)) = box17503_4_gram1116_run24 := by decide +kernel

private def box17503_4_gram1116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1116_run24.bind (run row17503Orientation.signs 1 0xa421))).map Grid.toRows)
private def box17503_4_gram1116_run32 : Option (Grid 11) := box17503_4_gram1116_run32Rows.map Grid.ofRows
private theorem box17503_4_gram1116_run32_eq : (box17503_4_gram1116_run24.bind (run row17503Orientation.signs 1 0xa421)) = box17503_4_gram1116_run32 := by decide +kernel

private theorem box17503_4_gram1116_run : box17503_4_gram1115_left.bind (run row17503Orientation.signs 33 0xa4212130321032a921a993a8a2984298a985a28592859183a9439543958254a193814381a94182a021a053a851a8928591849183954384a1a38193814381a0818031) = box17503_4_gram1116_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0xa4212130321032a921a993a8a2984298a985a28592859183a9439543958254a193814381a94182a021a053a851a8928591849183954384a1a38193814381a0818031 box17503_4_gram1116_run0_eq (run_from_eq row17503Orientation.signs 8 17 0xa4212130321032a921a993a8a2984298a985a28592859183a9439543958254a193814381a94182a021a053a851a892859184 box17503_4_gram1116_run8_eq (run_from_eq row17503Orientation.signs 8 9 0xa4212130321032a921a993a8a2984298a985a28592859183a9439543958254a19381 box17503_4_gram1116_run16_eq (run_from_eq row17503Orientation.signs 8 1 0xa4212130321032a921a993a8a2984298a985 box17503_4_gram1116_run24_eq (box17503_4_gram1116_run32_eq))))

def box17503_4_gram1116 : Tree 11 := .close 33 0xa4212130321032a921a993a8a2984298a985a28592859183a9439543958254a193814381a94182a021a053a851a8928591849183954384a1a38193814381a0818031
private theorem box17503_4_gram1116_checked : box17503_4_gram1116.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1115_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1116_run (by decide +kernel)

private def box17503_4_gram1117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1115_right.bind (run row17503Orientation.signs 8 0x809490529285954354a19381438182a053a851a850a8918340a1a381a0818031))).map Grid.toRows)
private def box17503_4_gram1117_run0 : Option (Grid 11) := box17503_4_gram1117_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1117_run0_eq : (box17503_4_gram1115_right.bind (run row17503Orientation.signs 8 0x809490529285954354a19381438182a053a851a850a8918340a1a381a0818031)) = box17503_4_gram1117_run0 := by decide +kernel

private def box17503_4_gram1117_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1117_run0.bind (run row17503Orientation.signs 8 0x809490529285954354a19381438182a0))).map Grid.toRows)
private def box17503_4_gram1117_run8 : Option (Grid 11) := box17503_4_gram1117_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1117_run8_eq : (box17503_4_gram1117_run0.bind (run row17503Orientation.signs 8 0x809490529285954354a19381438182a0)) = box17503_4_gram1117_run8 := by decide +kernel

private theorem box17503_4_gram1117_run : box17503_4_gram1115_right.bind (run row17503Orientation.signs 16 0x809490529285954354a19381438182a053a851a850a8918340a1a381a0818031) = box17503_4_gram1117_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x809490529285954354a19381438182a053a851a850a8918340a1a381a0818031 box17503_4_gram1117_run0_eq (box17503_4_gram1117_run8_eq)

def box17503_4_gram1117 : Tree 11 := .close 16 0x809490529285954354a19381438182a053a851a850a8918340a1a381a0818031
private theorem box17503_4_gram1117_checked : box17503_4_gram1117.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1115_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1117_run (by decide +kernel)

def box17503_4_gram1115 : Tree 11 := .split 12 0xa28582a0a28582a0a28582a0a28582a054a1a25153a851a8 1 8 (159150930339178) box17503_4_gram1116 box17503_4_gram1117
private theorem box17503_4_gram1115_checked : box17503_4_gram1115.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1114_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1115_run box17503_4_gram1115_left_eq box17503_4_gram1115_right_eq box17503_4_gram1116_checked box17503_4_gram1117_checked

private def box17503_4_gram1118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1114_right.bind (run row17503Orientation.signs 8 0x82a042a0a2859285954382a093a8a285a94182a0a28582a0918354a14381a25153a851a8918484a140a1a381a081))).map Grid.toRows)
private def box17503_4_gram1118_run0 : Option (Grid 11) := box17503_4_gram1118_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1118_run0_eq : (box17503_4_gram1114_right.bind (run row17503Orientation.signs 8 0x82a042a0a2859285954382a093a8a285a94182a0a28582a0918354a14381a25153a851a8918484a140a1a381a081)) = box17503_4_gram1118_run0 := by decide +kernel

private def box17503_4_gram1118_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1118_run0.bind (run row17503Orientation.signs 8 0x82a042a0a2859285954382a093a8a285a94182a0a28582a0918354a14381))).map Grid.toRows)
private def box17503_4_gram1118_run8 : Option (Grid 11) := box17503_4_gram1118_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1118_run8_eq : (box17503_4_gram1118_run0.bind (run row17503Orientation.signs 8 0x82a042a0a2859285954382a093a8a285a94182a0a28582a0918354a14381)) = box17503_4_gram1118_run8 := by decide +kernel

private def box17503_4_gram1118_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1118_run8.bind (run row17503Orientation.signs 7 0x82a042a0a2859285954382a093a8))).map Grid.toRows)
private def box17503_4_gram1118_run16 : Option (Grid 11) := box17503_4_gram1118_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1118_run16_eq : (box17503_4_gram1118_run8.bind (run row17503Orientation.signs 7 0x82a042a0a2859285954382a093a8)) = box17503_4_gram1118_run16 := by decide +kernel

private theorem box17503_4_gram1118_run : box17503_4_gram1114_right.bind (run row17503Orientation.signs 23 0x82a042a0a2859285954382a093a8a285a94182a0a28582a0918354a14381a25153a851a8918484a140a1a381a081) = box17503_4_gram1118_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x82a042a0a2859285954382a093a8a285a94182a0a28582a0918354a14381a25153a851a8918484a140a1a381a081 box17503_4_gram1118_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x82a042a0a2859285954382a093a8a285a94182a0a28582a0918354a14381 box17503_4_gram1118_run8_eq (box17503_4_gram1118_run16_eq))

private def box17503_4_gram1118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1118_run16 0 0 1 8 (159150930339178) false).map Grid.toRows)
private def box17503_4_gram1118_left : Option (Grid 11) := box17503_4_gram1118_leftRows.map Grid.ofRows
private theorem box17503_4_gram1118_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1118_run16 0 0 1 8 (159150930339178) false = box17503_4_gram1118_left := by decide +kernel

private def box17503_4_gram1118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1118_run16 0 0 1 8 (159150930339178) true).map Grid.toRows)
private def box17503_4_gram1118_right : Option (Grid 11) := box17503_4_gram1118_rightRows.map Grid.ofRows
private theorem box17503_4_gram1118_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1118_run16 0 0 1 8 (159150930339178) true = box17503_4_gram1118_right := by decide +kernel

private def box17503_4_gram1119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1118_left.bind (run row17503Orientation.signs 8 0x205442935092905254a1324093a892a851a890a850a84298a94384a140a1a3814381a08190318031))).map Grid.toRows)
private def box17503_4_gram1119_run0 : Option (Grid 11) := box17503_4_gram1119_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1119_run0_eq : (box17503_4_gram1118_left.bind (run row17503Orientation.signs 8 0x205442935092905254a1324093a892a851a890a850a84298a94384a140a1a3814381a08190318031)) = box17503_4_gram1119_run0 := by decide +kernel

private def box17503_4_gram1119_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1119_run0.bind (run row17503Orientation.signs 8 0x205442935092905254a1324093a892a851a890a850a84298))).map Grid.toRows)
private def box17503_4_gram1119_run8 : Option (Grid 11) := box17503_4_gram1119_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1119_run8_eq : (box17503_4_gram1119_run0.bind (run row17503Orientation.signs 8 0x205442935092905254a1324093a892a851a890a850a84298)) = box17503_4_gram1119_run8 := by decide +kernel

private def box17503_4_gram1119_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1119_run8.bind (run row17503Orientation.signs 4 0x2054429350929052))).map Grid.toRows)
private def box17503_4_gram1119_run16 : Option (Grid 11) := box17503_4_gram1119_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1119_run16_eq : (box17503_4_gram1119_run8.bind (run row17503Orientation.signs 4 0x2054429350929052)) = box17503_4_gram1119_run16 := by decide +kernel

private theorem box17503_4_gram1119_run : box17503_4_gram1118_left.bind (run row17503Orientation.signs 20 0x205442935092905254a1324093a892a851a890a850a84298a94384a140a1a3814381a08190318031) = box17503_4_gram1119_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x205442935092905254a1324093a892a851a890a850a84298a94384a140a1a3814381a08190318031 box17503_4_gram1119_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x205442935092905254a1324093a892a851a890a850a84298 box17503_4_gram1119_run8_eq (box17503_4_gram1119_run16_eq))

def box17503_4_gram1119 : Tree 11 := .close 20 0x205442935092905254a1324093a892a851a890a850a84298a94384a140a1a3814381a08190318031
private theorem box17503_4_gram1119_checked : box17503_4_gram1119.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1118_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1119_run (by decide +kernel)

private def box17503_4_gram1120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1118_right.bind (run row17503Orientation.signs 8 0x809440939052408193a892a850a8a943954384a1a381438150819031))).map Grid.toRows)
private def box17503_4_gram1120_run0 : Option (Grid 11) := box17503_4_gram1120_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1120_run0_eq : (box17503_4_gram1118_right.bind (run row17503Orientation.signs 8 0x809440939052408193a892a850a8a943954384a1a381438150819031)) = box17503_4_gram1120_run0 := by decide +kernel

private def box17503_4_gram1120_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1120_run0.bind (run row17503Orientation.signs 6 0x809440939052408193a892a8))).map Grid.toRows)
private def box17503_4_gram1120_run8 : Option (Grid 11) := box17503_4_gram1120_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1120_run8_eq : (box17503_4_gram1120_run0.bind (run row17503Orientation.signs 6 0x809440939052408193a892a8)) = box17503_4_gram1120_run8 := by decide +kernel

private theorem box17503_4_gram1120_run : box17503_4_gram1118_right.bind (run row17503Orientation.signs 14 0x809440939052408193a892a850a8a943954384a1a381438150819031) = box17503_4_gram1120_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x809440939052408193a892a850a8a943954384a1a381438150819031 box17503_4_gram1120_run0_eq (box17503_4_gram1120_run8_eq)

def box17503_4_gram1120 : Tree 11 := .close 14 0x809440939052408193a892a850a8a943954384a1a381438150819031
private theorem box17503_4_gram1120_checked : box17503_4_gram1120.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1118_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1120_run (by decide +kernel)

def box17503_4_gram1118 : Tree 11 := .split 23 0x82a042a0a2859285954382a093a8a285a94182a0a28582a0918354a14381a25153a851a8918484a140a1a381a081 1 8 (159150930339178) box17503_4_gram1119 box17503_4_gram1120
private theorem box17503_4_gram1118_checked : box17503_4_gram1118.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1114_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1118_run box17503_4_gram1118_left_eq box17503_4_gram1118_right_eq box17503_4_gram1119_checked box17503_4_gram1120_checked

def box17503_4_gram1114 : Tree 11 := .split 4 0x9381918484a1a081 8 10 (-29759997443729) box17503_4_gram1115 box17503_4_gram1118
private theorem box17503_4_gram1114_checked : box17503_4_gram1114.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1113_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1114_run box17503_4_gram1114_left_eq box17503_4_gram1114_right_eq box17503_4_gram1115_checked box17503_4_gram1118_checked

private def box17503_4_gram1121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1113_right.bind (run row17503Orientation.signs 7 0x9381903191a491839381a341a041))).map Grid.toRows)
private def box17503_4_gram1121_run0 : Option (Grid 11) := box17503_4_gram1121_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1121_run0_eq : (box17503_4_gram1113_right.bind (run row17503Orientation.signs 7 0x9381903191a491839381a341a041)) = box17503_4_gram1121_run0 := by decide +kernel

private theorem box17503_4_gram1121_run : box17503_4_gram1113_right.bind (run row17503Orientation.signs 7 0x9381903191a491839381a341a041) = box17503_4_gram1121_run0 :=
  box17503_4_gram1121_run0_eq

private def box17503_4_gram1121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1121_run0 0 0 8 10 (-29759997443729) false).map Grid.toRows)
private def box17503_4_gram1121_left : Option (Grid 11) := box17503_4_gram1121_leftRows.map Grid.ofRows
private theorem box17503_4_gram1121_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1121_run0 0 0 8 10 (-29759997443729) false = box17503_4_gram1121_left := by decide +kernel

private def box17503_4_gram1121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1121_run0 0 0 8 10 (-29759997443729) true).map Grid.toRows)
private def box17503_4_gram1121_right : Option (Grid 11) := box17503_4_gram1121_rightRows.map Grid.ofRows
private theorem box17503_4_gram1121_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1121_run0 0 0 8 10 (-29759997443729) true = box17503_4_gram1121_right := by decide +kernel

private def box17503_4_gram1122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1121_left.bind (run row17503Orientation.signs 2 0xa25151a8))).map Grid.toRows)
private def box17503_4_gram1122_run0 : Option (Grid 11) := box17503_4_gram1122_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1122_run0_eq : (box17503_4_gram1121_left.bind (run row17503Orientation.signs 2 0xa25151a8)) = box17503_4_gram1122_run0 := by decide +kernel

private theorem box17503_4_gram1122_run : box17503_4_gram1121_left.bind (run row17503Orientation.signs 2 0xa25151a8) = box17503_4_gram1122_run0 :=
  box17503_4_gram1122_run0_eq

private def box17503_4_gram1122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1122_run0 0 0 1 8 (159150930339178) false).map Grid.toRows)
private def box17503_4_gram1122_left : Option (Grid 11) := box17503_4_gram1122_leftRows.map Grid.ofRows
private theorem box17503_4_gram1122_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1122_run0 0 0 1 8 (159150930339178) false = box17503_4_gram1122_left := by decide +kernel

private def box17503_4_gram1122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1122_run0 0 0 1 8 (159150930339178) true).map Grid.toRows)
private def box17503_4_gram1122_right : Option (Grid 11) := box17503_4_gram1122_rightRows.map Grid.ofRows
private theorem box17503_4_gram1122_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1122_run0 0 0 1 8 (159150930339178) true = box17503_4_gram1122_right := by decide +kernel

private def box17503_4_gram1123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1122_left.bind (run row17503Orientation.signs 8 0x8410409890529285954354a19381438182a053a851a850a89184918384a140a1a381a0818031))).map Grid.toRows)
private def box17503_4_gram1123_run0 : Option (Grid 11) := box17503_4_gram1123_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1123_run0_eq : (box17503_4_gram1122_left.bind (run row17503Orientation.signs 8 0x8410409890529285954354a19381438182a053a851a850a89184918384a140a1a381a0818031)) = box17503_4_gram1123_run0 := by decide +kernel

private def box17503_4_gram1123_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1123_run0.bind (run row17503Orientation.signs 8 0x8410409890529285954354a19381438182a053a851a8))).map Grid.toRows)
private def box17503_4_gram1123_run8 : Option (Grid 11) := box17503_4_gram1123_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1123_run8_eq : (box17503_4_gram1123_run0.bind (run row17503Orientation.signs 8 0x8410409890529285954354a19381438182a053a851a8)) = box17503_4_gram1123_run8 := by decide +kernel

private def box17503_4_gram1123_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1123_run8.bind (run row17503Orientation.signs 3 0x841040989052))).map Grid.toRows)
private def box17503_4_gram1123_run16 : Option (Grid 11) := box17503_4_gram1123_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1123_run16_eq : (box17503_4_gram1123_run8.bind (run row17503Orientation.signs 3 0x841040989052)) = box17503_4_gram1123_run16 := by decide +kernel

private theorem box17503_4_gram1123_run : box17503_4_gram1122_left.bind (run row17503Orientation.signs 19 0x8410409890529285954354a19381438182a053a851a850a89184918384a140a1a381a0818031) = box17503_4_gram1123_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x8410409890529285954354a19381438182a053a851a850a89184918384a140a1a381a0818031 box17503_4_gram1123_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x8410409890529285954354a19381438182a053a851a8 box17503_4_gram1123_run8_eq (box17503_4_gram1123_run16_eq))

def box17503_4_gram1123 : Tree 11 := .close 19 0x8410409890529285954354a19381438182a053a851a850a89184918384a140a1a381a0818031
private theorem box17503_4_gram1123_checked : box17503_4_gram1123.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1122_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1123_run (by decide +kernel)

private def box17503_4_gram1124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1122_right.bind (run row17503Orientation.signs 8 0x80944093905292a1a251213032a993a890a8a2859183a943954382a093a8a28591a4a94354a193814381a94182a051a850a8918384a150a140a1a381a0818031))).map Grid.toRows)
private def box17503_4_gram1124_run0 : Option (Grid 11) := box17503_4_gram1124_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1124_run0_eq : (box17503_4_gram1122_right.bind (run row17503Orientation.signs 8 0x80944093905292a1a251213032a993a890a8a2859183a943954382a093a8a28591a4a94354a193814381a94182a051a850a8918384a150a140a1a381a0818031)) = box17503_4_gram1124_run0 := by decide +kernel

private def box17503_4_gram1124_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1124_run0.bind (run row17503Orientation.signs 8 0x80944093905292a1a251213032a993a890a8a2859183a943954382a093a8a28591a4a94354a193814381a94182a051a8))).map Grid.toRows)
private def box17503_4_gram1124_run8 : Option (Grid 11) := box17503_4_gram1124_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1124_run8_eq : (box17503_4_gram1124_run0.bind (run row17503Orientation.signs 8 0x80944093905292a1a251213032a993a890a8a2859183a943954382a093a8a28591a4a94354a193814381a94182a051a8)) = box17503_4_gram1124_run8 := by decide +kernel

private def box17503_4_gram1124_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1124_run8.bind (run row17503Orientation.signs 8 0x80944093905292a1a251213032a993a890a8a2859183a943954382a093a8a285))).map Grid.toRows)
private def box17503_4_gram1124_run16 : Option (Grid 11) := box17503_4_gram1124_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1124_run16_eq : (box17503_4_gram1124_run8.bind (run row17503Orientation.signs 8 0x80944093905292a1a251213032a993a890a8a2859183a943954382a093a8a285)) = box17503_4_gram1124_run16 := by decide +kernel

private def box17503_4_gram1124_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1124_run16.bind (run row17503Orientation.signs 8 0x80944093905292a1a251213032a993a8))).map Grid.toRows)
private def box17503_4_gram1124_run24 : Option (Grid 11) := box17503_4_gram1124_run24Rows.map Grid.ofRows
private theorem box17503_4_gram1124_run24_eq : (box17503_4_gram1124_run16.bind (run row17503Orientation.signs 8 0x80944093905292a1a251213032a993a8)) = box17503_4_gram1124_run24 := by decide +kernel

private theorem box17503_4_gram1124_run : box17503_4_gram1122_right.bind (run row17503Orientation.signs 32 0x80944093905292a1a251213032a993a890a8a2859183a943954382a093a8a28591a4a94354a193814381a94182a051a850a8918384a150a140a1a381a0818031) = box17503_4_gram1124_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x80944093905292a1a251213032a993a890a8a2859183a943954382a093a8a28591a4a94354a193814381a94182a051a850a8918384a150a140a1a381a0818031 box17503_4_gram1124_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x80944093905292a1a251213032a993a890a8a2859183a943954382a093a8a28591a4a94354a193814381a94182a051a8 box17503_4_gram1124_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x80944093905292a1a251213032a993a890a8a2859183a943954382a093a8a285 box17503_4_gram1124_run16_eq (box17503_4_gram1124_run24_eq)))

def box17503_4_gram1124 : Tree 11 := .close 32 0x80944093905292a1a251213032a993a890a8a2859183a943954382a093a8a28591a4a94354a193814381a94182a051a850a8918384a150a140a1a381a0818031
private theorem box17503_4_gram1124_checked : box17503_4_gram1124.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1122_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1124_run (by decide +kernel)

def box17503_4_gram1122 : Tree 11 := .split 2 0xa25151a8 1 8 (159150930339178) box17503_4_gram1123 box17503_4_gram1124
private theorem box17503_4_gram1122_checked : box17503_4_gram1122.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1121_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1122_run box17503_4_gram1122_left_eq box17503_4_gram1122_right_eq box17503_4_gram1123_checked box17503_4_gram1124_checked

private def box17503_4_gram1125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1121_right.bind (run row17503Orientation.signs 8 0x93a8a28582a0a285a94182a0a285918382a093a8a285a94182a0a285918382a0a28582a054a1a25153a851a8918484a1a081))).map Grid.toRows)
private def box17503_4_gram1125_run0 : Option (Grid 11) := box17503_4_gram1125_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1125_run0_eq : (box17503_4_gram1121_right.bind (run row17503Orientation.signs 8 0x93a8a28582a0a285a94182a0a285918382a093a8a285a94182a0a285918382a0a28582a054a1a25153a851a8918484a1a081)) = box17503_4_gram1125_run0 := by decide +kernel

private def box17503_4_gram1125_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1125_run0.bind (run row17503Orientation.signs 8 0x93a8a28582a0a285a94182a0a285918382a093a8a285a94182a0a285918382a0a285))).map Grid.toRows)
private def box17503_4_gram1125_run8 : Option (Grid 11) := box17503_4_gram1125_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1125_run8_eq : (box17503_4_gram1125_run0.bind (run row17503Orientation.signs 8 0x93a8a28582a0a285a94182a0a285918382a093a8a285a94182a0a285918382a0a285)) = box17503_4_gram1125_run8 := by decide +kernel

private def box17503_4_gram1125_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1125_run8.bind (run row17503Orientation.signs 8 0x93a8a28582a0a285a94182a0a285918382a0))).map Grid.toRows)
private def box17503_4_gram1125_run16 : Option (Grid 11) := box17503_4_gram1125_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1125_run16_eq : (box17503_4_gram1125_run8.bind (run row17503Orientation.signs 8 0x93a8a28582a0a285a94182a0a285918382a0)) = box17503_4_gram1125_run16 := by decide +kernel

private def box17503_4_gram1125_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1125_run16.bind (run row17503Orientation.signs 1 0x93a8))).map Grid.toRows)
private def box17503_4_gram1125_run24 : Option (Grid 11) := box17503_4_gram1125_run24Rows.map Grid.ofRows
private theorem box17503_4_gram1125_run24_eq : (box17503_4_gram1125_run16.bind (run row17503Orientation.signs 1 0x93a8)) = box17503_4_gram1125_run24 := by decide +kernel

private theorem box17503_4_gram1125_run : box17503_4_gram1121_right.bind (run row17503Orientation.signs 25 0x93a8a28582a0a285a94182a0a285918382a093a8a285a94182a0a285918382a0a28582a054a1a25153a851a8918484a1a081) = box17503_4_gram1125_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x93a8a28582a0a285a94182a0a285918382a093a8a285a94182a0a285918382a0a28582a054a1a25153a851a8918484a1a081 box17503_4_gram1125_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x93a8a28582a0a285a94182a0a285918382a093a8a285a94182a0a285918382a0a285 box17503_4_gram1125_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x93a8a28582a0a285a94182a0a285918382a0 box17503_4_gram1125_run16_eq (box17503_4_gram1125_run24_eq)))

private def box17503_4_gram1125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1125_run24 0 0 1 8 (159150930339178) false).map Grid.toRows)
private def box17503_4_gram1125_left : Option (Grid 11) := box17503_4_gram1125_leftRows.map Grid.ofRows
private theorem box17503_4_gram1125_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1125_run24 0 0 1 8 (159150930339178) false = box17503_4_gram1125_left := by decide +kernel

private def box17503_4_gram1125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1125_run24 0 0 1 8 (159150930339178) true).map Grid.toRows)
private def box17503_4_gram1125_right : Option (Grid 11) := box17503_4_gram1125_rightRows.map Grid.ofRows
private theorem box17503_4_gram1125_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1125_run24 0 0 1 8 (159150930339178) true = box17503_4_gram1125_right := by decide +kernel

private def box17503_4_gram1126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1125_left.bind (run row17503Orientation.signs 8 0x80944093905293a892a890a850a89285a943954340a1a3814381a08150818031))).map Grid.toRows)
private def box17503_4_gram1126_run0 : Option (Grid 11) := box17503_4_gram1126_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1126_run0_eq : (box17503_4_gram1125_left.bind (run row17503Orientation.signs 8 0x80944093905293a892a890a850a89285a943954340a1a3814381a08150818031)) = box17503_4_gram1126_run0 := by decide +kernel

private def box17503_4_gram1126_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1126_run0.bind (run row17503Orientation.signs 8 0x80944093905293a892a890a850a89285))).map Grid.toRows)
private def box17503_4_gram1126_run8 : Option (Grid 11) := box17503_4_gram1126_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1126_run8_eq : (box17503_4_gram1126_run0.bind (run row17503Orientation.signs 8 0x80944093905293a892a890a850a89285)) = box17503_4_gram1126_run8 := by decide +kernel

private theorem box17503_4_gram1126_run : box17503_4_gram1125_left.bind (run row17503Orientation.signs 16 0x80944093905293a892a890a850a89285a943954340a1a3814381a08150818031) = box17503_4_gram1126_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x80944093905293a892a890a850a89285a943954340a1a3814381a08150818031 box17503_4_gram1126_run0_eq (box17503_4_gram1126_run8_eq)

def box17503_4_gram1126 : Tree 11 := .close 16 0x80944093905293a892a890a850a89285a943954340a1a3814381a08150818031
private theorem box17503_4_gram1126_checked : box17503_4_gram1126.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1125_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1126_run (by decide +kernel)

private def box17503_4_gram1127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1125_right.bind (run row17503Orientation.signs 8 0x80944093905293a892a890a850a89285a943954384a140a1a3814381a08150818031))).map Grid.toRows)
private def box17503_4_gram1127_run0 : Option (Grid 11) := box17503_4_gram1127_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1127_run0_eq : (box17503_4_gram1125_right.bind (run row17503Orientation.signs 8 0x80944093905293a892a890a850a89285a943954384a140a1a3814381a08150818031)) = box17503_4_gram1127_run0 := by decide +kernel

private def box17503_4_gram1127_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1127_run0.bind (run row17503Orientation.signs 8 0x80944093905293a892a890a850a89285a943))).map Grid.toRows)
private def box17503_4_gram1127_run8 : Option (Grid 11) := box17503_4_gram1127_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1127_run8_eq : (box17503_4_gram1127_run0.bind (run row17503Orientation.signs 8 0x80944093905293a892a890a850a89285a943)) = box17503_4_gram1127_run8 := by decide +kernel

private def box17503_4_gram1127_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1127_run8.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_4_gram1127_run16 : Option (Grid 11) := box17503_4_gram1127_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1127_run16_eq : (box17503_4_gram1127_run8.bind (run row17503Orientation.signs 1 0x8094)) = box17503_4_gram1127_run16 := by decide +kernel

private theorem box17503_4_gram1127_run : box17503_4_gram1125_right.bind (run row17503Orientation.signs 17 0x80944093905293a892a890a850a89285a943954384a140a1a3814381a08150818031) = box17503_4_gram1127_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x80944093905293a892a890a850a89285a943954384a140a1a3814381a08150818031 box17503_4_gram1127_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x80944093905293a892a890a850a89285a943 box17503_4_gram1127_run8_eq (box17503_4_gram1127_run16_eq))

def box17503_4_gram1127 : Tree 11 := .close 17 0x80944093905293a892a890a850a89285a943954384a140a1a3814381a08150818031
private theorem box17503_4_gram1127_checked : box17503_4_gram1127.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1125_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1127_run (by decide +kernel)

def box17503_4_gram1125 : Tree 11 := .split 25 0x93a8a28582a0a285a94182a0a285918382a093a8a285a94182a0a285918382a0a28582a054a1a25153a851a8918484a1a081 1 8 (159150930339178) box17503_4_gram1126 box17503_4_gram1127
private theorem box17503_4_gram1125_checked : box17503_4_gram1125.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1121_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1125_run box17503_4_gram1125_left_eq box17503_4_gram1125_right_eq box17503_4_gram1126_checked box17503_4_gram1127_checked

def box17503_4_gram1121 : Tree 11 := .split 7 0x9381903191a491839381a341a041 8 10 (-29759997443729) box17503_4_gram1122 box17503_4_gram1125
private theorem box17503_4_gram1121_checked : box17503_4_gram1121.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1113_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1121_run box17503_4_gram1121_left_eq box17503_4_gram1121_right_eq box17503_4_gram1122_checked box17503_4_gram1125_checked

def box17503_4_gram1113 : Tree 11 := .split 6 0x84a554a151a451a8a0838031 1 10 (157919275764189) box17503_4_gram1114 box17503_4_gram1121
private theorem box17503_4_gram1113_checked : box17503_4_gram1113.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1112_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1113_run box17503_4_gram1113_left_eq box17503_4_gram1113_right_eq box17503_4_gram1114_checked box17503_4_gram1121_checked

private def box17503_4_gram1128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1112_right.bind (run row17503Orientation.signs 5 0x938191a451a4918351a8))).map Grid.toRows)
private def box17503_4_gram1128_run0 : Option (Grid 11) := box17503_4_gram1128_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1128_run0_eq : (box17503_4_gram1112_right.bind (run row17503Orientation.signs 5 0x938191a451a4918351a8)) = box17503_4_gram1128_run0 := by decide +kernel

private theorem box17503_4_gram1128_run : box17503_4_gram1112_right.bind (run row17503Orientation.signs 5 0x938191a451a4918351a8) = box17503_4_gram1128_run0 :=
  box17503_4_gram1128_run0_eq

private def box17503_4_gram1128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1128_run0 0 0 1 10 (157919275764189) false).map Grid.toRows)
private def box17503_4_gram1128_left : Option (Grid 11) := box17503_4_gram1128_leftRows.map Grid.ofRows
private theorem box17503_4_gram1128_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1128_run0 0 0 1 10 (157919275764189) false = box17503_4_gram1128_left := by decide +kernel

private def box17503_4_gram1128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1128_run0 0 0 1 10 (157919275764189) true).map Grid.toRows)
private def box17503_4_gram1128_right : Option (Grid 11) := box17503_4_gram1128_rightRows.map Grid.ofRows
private theorem box17503_4_gram1128_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1128_run0 0 0 1 10 (157919275764189) true = box17503_4_gram1128_right := by decide +kernel

private def box17503_4_gram1129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1128_left.bind (run row17503Orientation.signs 3 0x84a184a554a1))).map Grid.toRows)
private def box17503_4_gram1129_run0 : Option (Grid 11) := box17503_4_gram1129_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1129_run0_eq : (box17503_4_gram1128_left.bind (run row17503Orientation.signs 3 0x84a184a554a1)) = box17503_4_gram1129_run0 := by decide +kernel

private theorem box17503_4_gram1129_run : box17503_4_gram1128_left.bind (run row17503Orientation.signs 3 0x84a184a554a1) = box17503_4_gram1129_run0 :=
  box17503_4_gram1129_run0_eq

private def box17503_4_gram1129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1129_run0 0 0 8 10 (-29759997443729) false).map Grid.toRows)
private def box17503_4_gram1129_left : Option (Grid 11) := box17503_4_gram1129_leftRows.map Grid.ofRows
private theorem box17503_4_gram1129_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1129_run0 0 0 8 10 (-29759997443729) false = box17503_4_gram1129_left := by decide +kernel

private def box17503_4_gram1129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1129_run0 0 0 8 10 (-29759997443729) true).map Grid.toRows)
private def box17503_4_gram1129_right : Option (Grid 11) := box17503_4_gram1129_rightRows.map Grid.ofRows
private theorem box17503_4_gram1129_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1129_run0 0 0 8 10 (-29759997443729) true = box17503_4_gram1129_right := by decide +kernel

private def box17503_4_gram1130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1129_left.bind (run row17503Orientation.signs 8 0x93a8a94191a4918393a8a94191a4918393a8a94191a4918393a8a94151a4918354a1a25193a891a4a94191a451a4918354a193a851a454a1a94153a851a891a49183))).map Grid.toRows)
private def box17503_4_gram1130_run0 : Option (Grid 11) := box17503_4_gram1130_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1130_run0_eq : (box17503_4_gram1129_left.bind (run row17503Orientation.signs 8 0x93a8a94191a4918393a8a94191a4918393a8a94191a4918393a8a94151a4918354a1a25193a891a4a94191a451a4918354a193a851a454a1a94153a851a891a49183)) = box17503_4_gram1130_run0 := by decide +kernel

private def box17503_4_gram1130_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1130_run0.bind (run row17503Orientation.signs 8 0x93a8a94191a4918393a8a94191a4918393a8a94191a4918393a8a94151a4918354a1a25193a891a4a94191a451a4918354a1))).map Grid.toRows)
private def box17503_4_gram1130_run8 : Option (Grid 11) := box17503_4_gram1130_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1130_run8_eq : (box17503_4_gram1130_run0.bind (run row17503Orientation.signs 8 0x93a8a94191a4918393a8a94191a4918393a8a94191a4918393a8a94151a4918354a1a25193a891a4a94191a451a4918354a1)) = box17503_4_gram1130_run8 := by decide +kernel

private def box17503_4_gram1130_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1130_run8.bind (run row17503Orientation.signs 8 0x93a8a94191a4918393a8a94191a4918393a8a94191a4918393a8a94151a4918354a1))).map Grid.toRows)
private def box17503_4_gram1130_run16 : Option (Grid 11) := box17503_4_gram1130_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1130_run16_eq : (box17503_4_gram1130_run8.bind (run row17503Orientation.signs 8 0x93a8a94191a4918393a8a94191a4918393a8a94191a4918393a8a94151a4918354a1)) = box17503_4_gram1130_run16 := by decide +kernel

private def box17503_4_gram1130_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1130_run16.bind (run row17503Orientation.signs 8 0x93a8a94191a4918393a8a94191a4918393a8))).map Grid.toRows)
private def box17503_4_gram1130_run24 : Option (Grid 11) := box17503_4_gram1130_run24Rows.map Grid.ofRows
private theorem box17503_4_gram1130_run24_eq : (box17503_4_gram1130_run16.bind (run row17503Orientation.signs 8 0x93a8a94191a4918393a8a94191a4918393a8)) = box17503_4_gram1130_run24 := by decide +kernel

private def box17503_4_gram1130_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1130_run24.bind (run row17503Orientation.signs 1 0x93a8))).map Grid.toRows)
private def box17503_4_gram1130_run32 : Option (Grid 11) := box17503_4_gram1130_run32Rows.map Grid.ofRows
private theorem box17503_4_gram1130_run32_eq : (box17503_4_gram1130_run24.bind (run row17503Orientation.signs 1 0x93a8)) = box17503_4_gram1130_run32 := by decide +kernel

private theorem box17503_4_gram1130_run : box17503_4_gram1129_left.bind (run row17503Orientation.signs 33 0x93a8a94191a4918393a8a94191a4918393a8a94191a4918393a8a94151a4918354a1a25193a891a4a94191a451a4918354a193a851a454a1a94153a851a891a49183) = box17503_4_gram1130_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x93a8a94191a4918393a8a94191a4918393a8a94191a4918393a8a94151a4918354a1a25193a891a4a94191a451a4918354a193a851a454a1a94153a851a891a49183 box17503_4_gram1130_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x93a8a94191a4918393a8a94191a4918393a8a94191a4918393a8a94151a4918354a1a25193a891a4a94191a451a4918354a1 box17503_4_gram1130_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x93a8a94191a4918393a8a94191a4918393a8a94191a4918393a8a94151a4918354a1 box17503_4_gram1130_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x93a8a94191a4918393a8a94191a4918393a8 box17503_4_gram1130_run24_eq (box17503_4_gram1130_run32_eq))))

private def box17503_4_gram1130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1130_run32 0 0 1 8 (183961682953278) false).map Grid.toRows)
private def box17503_4_gram1130_left : Option (Grid 11) := box17503_4_gram1130_leftRows.map Grid.ofRows
private theorem box17503_4_gram1130_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1130_run32 0 0 1 8 (183961682953278) false = box17503_4_gram1130_left := by decide +kernel

private def box17503_4_gram1130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1130_run32 0 0 1 8 (183961682953278) true).map Grid.toRows)
private def box17503_4_gram1130_right : Option (Grid 11) := box17503_4_gram1130_rightRows.map Grid.ofRows
private theorem box17503_4_gram1130_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1130_run32 0 0 1 8 (183961682953278) true = box17503_4_gram1130_right := by decide +kernel

private def box17503_4_gram1131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1130_left.bind (run row17503Orientation.signs 8 0xa84184909052928582a095a850a8a943954384a150a140a1a3814381a08190318031))).map Grid.toRows)
private def box17503_4_gram1131_run0 : Option (Grid 11) := box17503_4_gram1131_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1131_run0_eq : (box17503_4_gram1130_left.bind (run row17503Orientation.signs 8 0xa84184909052928582a095a850a8a943954384a150a140a1a3814381a08190318031)) = box17503_4_gram1131_run0 := by decide +kernel

private def box17503_4_gram1131_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1131_run0.bind (run row17503Orientation.signs 8 0xa84184909052928582a095a850a8a9439543))).map Grid.toRows)
private def box17503_4_gram1131_run8 : Option (Grid 11) := box17503_4_gram1131_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1131_run8_eq : (box17503_4_gram1131_run0.bind (run row17503Orientation.signs 8 0xa84184909052928582a095a850a8a9439543)) = box17503_4_gram1131_run8 := by decide +kernel

private def box17503_4_gram1131_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1131_run8.bind (run row17503Orientation.signs 1 0xa841))).map Grid.toRows)
private def box17503_4_gram1131_run16 : Option (Grid 11) := box17503_4_gram1131_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1131_run16_eq : (box17503_4_gram1131_run8.bind (run row17503Orientation.signs 1 0xa841)) = box17503_4_gram1131_run16 := by decide +kernel

private theorem box17503_4_gram1131_run : box17503_4_gram1130_left.bind (run row17503Orientation.signs 17 0xa84184909052928582a095a850a8a943954384a150a140a1a3814381a08190318031) = box17503_4_gram1131_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa84184909052928582a095a850a8a943954384a150a140a1a3814381a08190318031 box17503_4_gram1131_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa84184909052928582a095a850a8a9439543 box17503_4_gram1131_run8_eq (box17503_4_gram1131_run16_eq))

def box17503_4_gram1131 : Tree 11 := .close 17 0xa84184909052928582a095a850a8a943954384a150a140a1a3814381a08190318031
private theorem box17503_4_gram1131_checked : box17503_4_gram1131.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1130_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1131_run (by decide +kernel)

private def box17503_4_gram1132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1130_right.bind (run row17503Orientation.signs 8 0x429882a582a4a2934293924343818490a280428084104210321093a8a098409882a582958493a94390524381a2514251215095a893a892a8509882a5829551a48493a943905254a192a14381a251a9419031215095a893a851a850a891a49183a943954384a140a1a3814381a08150818031))).map Grid.toRows)
private def box17503_4_gram1132_run0 : Option (Grid 11) := box17503_4_gram1132_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1132_run0_eq : (box17503_4_gram1130_right.bind (run row17503Orientation.signs 8 0x429882a582a4a2934293924343818490a280428084104210321093a8a098409882a582958493a94390524381a2514251215095a893a892a8509882a5829551a48493a943905254a192a14381a251a9419031215095a893a851a850a891a49183a943954384a140a1a3814381a08150818031)) = box17503_4_gram1132_run0 := by decide +kernel

private def box17503_4_gram1132_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1132_run0.bind (run row17503Orientation.signs 8 0x429882a582a4a2934293924343818490a280428084104210321093a8a098409882a582958493a94390524381a2514251215095a893a892a8509882a5829551a48493a943905254a192a14381a251a9419031215095a893a851a850a891a49183a943))).map Grid.toRows)
private def box17503_4_gram1132_run8 : Option (Grid 11) := box17503_4_gram1132_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1132_run8_eq : (box17503_4_gram1132_run0.bind (run row17503Orientation.signs 8 0x429882a582a4a2934293924343818490a280428084104210321093a8a098409882a582958493a94390524381a2514251215095a893a892a8509882a5829551a48493a943905254a192a14381a251a9419031215095a893a851a850a891a49183a943)) = box17503_4_gram1132_run8 := by decide +kernel

private def box17503_4_gram1132_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1132_run8.bind (run row17503Orientation.signs 8 0x429882a582a4a2934293924343818490a280428084104210321093a8a098409882a582958493a94390524381a2514251215095a893a892a8509882a5829551a48493a943905254a192a14381a251a9419031))).map Grid.toRows)
private def box17503_4_gram1132_run16 : Option (Grid 11) := box17503_4_gram1132_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1132_run16_eq : (box17503_4_gram1132_run8.bind (run row17503Orientation.signs 8 0x429882a582a4a2934293924343818490a280428084104210321093a8a098409882a582958493a94390524381a2514251215095a893a892a8509882a5829551a48493a943905254a192a14381a251a9419031)) = box17503_4_gram1132_run16 := by decide +kernel

private def box17503_4_gram1132_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1132_run16.bind (run row17503Orientation.signs 8 0x429882a582a4a2934293924343818490a280428084104210321093a8a098409882a582958493a94390524381a2514251215095a893a892a8509882a5829551a48493))).map Grid.toRows)
private def box17503_4_gram1132_run24 : Option (Grid 11) := box17503_4_gram1132_run24Rows.map Grid.ofRows
private theorem box17503_4_gram1132_run24_eq : (box17503_4_gram1132_run16.bind (run row17503Orientation.signs 8 0x429882a582a4a2934293924343818490a280428084104210321093a8a098409882a582958493a94390524381a2514251215095a893a892a8509882a5829551a48493)) = box17503_4_gram1132_run24 := by decide +kernel

private def box17503_4_gram1132_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1132_run24.bind (run row17503Orientation.signs 8 0x429882a582a4a2934293924343818490a280428084104210321093a8a098409882a582958493a94390524381a25142512150))).map Grid.toRows)
private def box17503_4_gram1132_run32 : Option (Grid 11) := box17503_4_gram1132_run32Rows.map Grid.ofRows
private theorem box17503_4_gram1132_run32_eq : (box17503_4_gram1132_run24.bind (run row17503Orientation.signs 8 0x429882a582a4a2934293924343818490a280428084104210321093a8a098409882a582958493a94390524381a25142512150)) = box17503_4_gram1132_run32 := by decide +kernel

private def box17503_4_gram1132_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1132_run32.bind (run row17503Orientation.signs 8 0x429882a582a4a2934293924343818490a280428084104210321093a8a098409882a5))).map Grid.toRows)
private def box17503_4_gram1132_run40 : Option (Grid 11) := box17503_4_gram1132_run40Rows.map Grid.ofRows
private theorem box17503_4_gram1132_run40_eq : (box17503_4_gram1132_run32.bind (run row17503Orientation.signs 8 0x429882a582a4a2934293924343818490a280428084104210321093a8a098409882a5)) = box17503_4_gram1132_run40 := by decide +kernel

private def box17503_4_gram1132_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1132_run40.bind (run row17503Orientation.signs 8 0x429882a582a4a2934293924343818490a280))).map Grid.toRows)
private def box17503_4_gram1132_run48 : Option (Grid 11) := box17503_4_gram1132_run48Rows.map Grid.ofRows
private theorem box17503_4_gram1132_run48_eq : (box17503_4_gram1132_run40.bind (run row17503Orientation.signs 8 0x429882a582a4a2934293924343818490a280)) = box17503_4_gram1132_run48 := by decide +kernel

private def box17503_4_gram1132_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1132_run48.bind (run row17503Orientation.signs 1 0x4298))).map Grid.toRows)
private def box17503_4_gram1132_run56 : Option (Grid 11) := box17503_4_gram1132_run56Rows.map Grid.ofRows
private theorem box17503_4_gram1132_run56_eq : (box17503_4_gram1132_run48.bind (run row17503Orientation.signs 1 0x4298)) = box17503_4_gram1132_run56 := by decide +kernel

private theorem box17503_4_gram1132_run : box17503_4_gram1130_right.bind (run row17503Orientation.signs 57 0x429882a582a4a2934293924343818490a280428084104210321093a8a098409882a582958493a94390524381a2514251215095a893a892a8509882a5829551a48493a943905254a192a14381a251a9419031215095a893a851a850a891a49183a943954384a140a1a3814381a08150818031) = box17503_4_gram1132_run56 :=
  run_from_eq row17503Orientation.signs 8 49 0x429882a582a4a2934293924343818490a280428084104210321093a8a098409882a582958493a94390524381a2514251215095a893a892a8509882a5829551a48493a943905254a192a14381a251a9419031215095a893a851a850a891a49183a943954384a140a1a3814381a08150818031 box17503_4_gram1132_run0_eq (run_from_eq row17503Orientation.signs 8 41 0x429882a582a4a2934293924343818490a280428084104210321093a8a098409882a582958493a94390524381a2514251215095a893a892a8509882a5829551a48493a943905254a192a14381a251a9419031215095a893a851a850a891a49183a943 box17503_4_gram1132_run8_eq (run_from_eq row17503Orientation.signs 8 33 0x429882a582a4a2934293924343818490a280428084104210321093a8a098409882a582958493a94390524381a2514251215095a893a892a8509882a5829551a48493a943905254a192a14381a251a9419031 box17503_4_gram1132_run16_eq (run_from_eq row17503Orientation.signs 8 25 0x429882a582a4a2934293924343818490a280428084104210321093a8a098409882a582958493a94390524381a2514251215095a893a892a8509882a5829551a48493 box17503_4_gram1132_run24_eq (run_from_eq row17503Orientation.signs 8 17 0x429882a582a4a2934293924343818490a280428084104210321093a8a098409882a582958493a94390524381a25142512150 box17503_4_gram1132_run32_eq (run_from_eq row17503Orientation.signs 8 9 0x429882a582a4a2934293924343818490a280428084104210321093a8a098409882a5 box17503_4_gram1132_run40_eq (run_from_eq row17503Orientation.signs 8 1 0x429882a582a4a2934293924343818490a280 box17503_4_gram1132_run48_eq (box17503_4_gram1132_run56_eq)))))))

def box17503_4_gram1132 : Tree 11 := .close 57 0x429882a582a4a2934293924343818490a280428084104210321093a8a098409882a582958493a94390524381a2514251215095a893a892a8509882a5829551a48493a943905254a192a14381a251a9419031215095a893a851a850a891a49183a943954384a140a1a3814381a08150818031
private theorem box17503_4_gram1132_checked : box17503_4_gram1132.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1130_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1132_run (by decide +kernel)

def box17503_4_gram1130 : Tree 11 := .split 33 0x93a8a94191a4918393a8a94191a4918393a8a94191a4918393a8a94151a4918354a1a25193a891a4a94191a451a4918354a193a851a454a1a94153a851a891a49183 1 8 (183961682953278) box17503_4_gram1131 box17503_4_gram1132
private theorem box17503_4_gram1130_checked : box17503_4_gram1130.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1129_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1130_run box17503_4_gram1130_left_eq box17503_4_gram1130_right_eq box17503_4_gram1131_checked box17503_4_gram1132_checked

private def box17503_4_gram1133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1129_right.bind (run row17503Orientation.signs 8 0x93a8a941918393a891a4a941918393a8a251a94151a4918354a151a8))).map Grid.toRows)
private def box17503_4_gram1133_run0 : Option (Grid 11) := box17503_4_gram1133_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1133_run0_eq : (box17503_4_gram1129_right.bind (run row17503Orientation.signs 8 0x93a8a941918393a891a4a941918393a8a251a94151a4918354a151a8)) = box17503_4_gram1133_run0 := by decide +kernel

private def box17503_4_gram1133_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1133_run0.bind (run row17503Orientation.signs 6 0x93a8a941918393a891a4a941))).map Grid.toRows)
private def box17503_4_gram1133_run8 : Option (Grid 11) := box17503_4_gram1133_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1133_run8_eq : (box17503_4_gram1133_run0.bind (run row17503Orientation.signs 6 0x93a8a941918393a891a4a941)) = box17503_4_gram1133_run8 := by decide +kernel

private theorem box17503_4_gram1133_run : box17503_4_gram1129_right.bind (run row17503Orientation.signs 14 0x93a8a941918393a891a4a941918393a8a251a94151a4918354a151a8) = box17503_4_gram1133_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x93a8a941918393a891a4a941918393a8a251a94151a4918354a151a8 box17503_4_gram1133_run0_eq (box17503_4_gram1133_run8_eq)

private def box17503_4_gram1133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1133_run8 0 0 1 8 (183961682953278) false).map Grid.toRows)
private def box17503_4_gram1133_left : Option (Grid 11) := box17503_4_gram1133_leftRows.map Grid.ofRows
private theorem box17503_4_gram1133_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1133_run8 0 0 1 8 (183961682953278) false = box17503_4_gram1133_left := by decide +kernel

private def box17503_4_gram1133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1133_run8 0 0 1 8 (183961682953278) true).map Grid.toRows)
private def box17503_4_gram1133_right : Option (Grid 11) := box17503_4_gram1133_rightRows.map Grid.ofRows
private theorem box17503_4_gram1133_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1133_run8 0 0 1 8 (183961682953278) true = box17503_4_gram1133_right := by decide +kernel

private def box17503_4_gram1134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1133_left.bind (run row17503Orientation.signs 8 0x80944093905240a150a8a0989285954390524381a94182a0a2859285918484939183954354a1438182a093a853a851a850a884a1a381a081508190318031))).map Grid.toRows)
private def box17503_4_gram1134_run0 : Option (Grid 11) := box17503_4_gram1134_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1134_run0_eq : (box17503_4_gram1133_left.bind (run row17503Orientation.signs 8 0x80944093905240a150a8a0989285954390524381a94182a0a2859285918484939183954354a1438182a093a853a851a850a884a1a381a081508190318031)) = box17503_4_gram1134_run0 := by decide +kernel

private def box17503_4_gram1134_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1134_run0.bind (run row17503Orientation.signs 8 0x80944093905240a150a8a0989285954390524381a94182a0a2859285918484939183954354a1438182a093a853a8))).map Grid.toRows)
private def box17503_4_gram1134_run8 : Option (Grid 11) := box17503_4_gram1134_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1134_run8_eq : (box17503_4_gram1134_run0.bind (run row17503Orientation.signs 8 0x80944093905240a150a8a0989285954390524381a94182a0a2859285918484939183954354a1438182a093a853a8)) = box17503_4_gram1134_run8 := by decide +kernel

private def box17503_4_gram1134_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1134_run8.bind (run row17503Orientation.signs 8 0x80944093905240a150a8a0989285954390524381a94182a0a28592859184))).map Grid.toRows)
private def box17503_4_gram1134_run16 : Option (Grid 11) := box17503_4_gram1134_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1134_run16_eq : (box17503_4_gram1134_run8.bind (run row17503Orientation.signs 8 0x80944093905240a150a8a0989285954390524381a94182a0a28592859184)) = box17503_4_gram1134_run16 := by decide +kernel

private def box17503_4_gram1134_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1134_run16.bind (run row17503Orientation.signs 7 0x80944093905240a150a8a0989285))).map Grid.toRows)
private def box17503_4_gram1134_run24 : Option (Grid 11) := box17503_4_gram1134_run24Rows.map Grid.ofRows
private theorem box17503_4_gram1134_run24_eq : (box17503_4_gram1134_run16.bind (run row17503Orientation.signs 7 0x80944093905240a150a8a0989285)) = box17503_4_gram1134_run24 := by decide +kernel

private theorem box17503_4_gram1134_run : box17503_4_gram1133_left.bind (run row17503Orientation.signs 31 0x80944093905240a150a8a0989285954390524381a94182a0a2859285918484939183954354a1438182a093a853a851a850a884a1a381a081508190318031) = box17503_4_gram1134_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x80944093905240a150a8a0989285954390524381a94182a0a2859285918484939183954354a1438182a093a853a851a850a884a1a381a081508190318031 box17503_4_gram1134_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x80944093905240a150a8a0989285954390524381a94182a0a2859285918484939183954354a1438182a093a853a8 box17503_4_gram1134_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x80944093905240a150a8a0989285954390524381a94182a0a28592859184 box17503_4_gram1134_run16_eq (box17503_4_gram1134_run24_eq)))

def box17503_4_gram1134 : Tree 11 := .close 31 0x80944093905240a150a8a0989285954390524381a94182a0a2859285918484939183954354a1438182a093a853a851a850a884a1a381a081508190318031
private theorem box17503_4_gram1134_checked : box17503_4_gram1134.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1133_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1134_run (by decide +kernel)

private def box17503_4_gram1135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1133_right.bind (run row17503Orientation.signs 8 0x3041438084104098849390524381503195a8928551a48493954354a14381a94182a093a853a851a850a891a484939183a94384a140a1a3814381a081508190318031))).map Grid.toRows)
private def box17503_4_gram1135_run0 : Option (Grid 11) := box17503_4_gram1135_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1135_run0_eq : (box17503_4_gram1133_right.bind (run row17503Orientation.signs 8 0x3041438084104098849390524381503195a8928551a48493954354a14381a94182a093a853a851a850a891a484939183a94384a140a1a3814381a081508190318031)) = box17503_4_gram1135_run0 := by decide +kernel

private def box17503_4_gram1135_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1135_run0.bind (run row17503Orientation.signs 8 0x3041438084104098849390524381503195a8928551a48493954354a14381a94182a093a853a851a850a891a484939183a943))).map Grid.toRows)
private def box17503_4_gram1135_run8 : Option (Grid 11) := box17503_4_gram1135_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1135_run8_eq : (box17503_4_gram1135_run0.bind (run row17503Orientation.signs 8 0x3041438084104098849390524381503195a8928551a48493954354a14381a94182a093a853a851a850a891a484939183a943)) = box17503_4_gram1135_run8 := by decide +kernel

private def box17503_4_gram1135_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1135_run8.bind (run row17503Orientation.signs 8 0x3041438084104098849390524381503195a8928551a48493954354a14381a94182a0))).map Grid.toRows)
private def box17503_4_gram1135_run16 : Option (Grid 11) := box17503_4_gram1135_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1135_run16_eq : (box17503_4_gram1135_run8.bind (run row17503Orientation.signs 8 0x3041438084104098849390524381503195a8928551a48493954354a14381a94182a0)) = box17503_4_gram1135_run16 := by decide +kernel

private def box17503_4_gram1135_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1135_run16.bind (run row17503Orientation.signs 8 0x3041438084104098849390524381503195a8))).map Grid.toRows)
private def box17503_4_gram1135_run24 : Option (Grid 11) := box17503_4_gram1135_run24Rows.map Grid.ofRows
private theorem box17503_4_gram1135_run24_eq : (box17503_4_gram1135_run16.bind (run row17503Orientation.signs 8 0x3041438084104098849390524381503195a8)) = box17503_4_gram1135_run24 := by decide +kernel

private def box17503_4_gram1135_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1135_run24.bind (run row17503Orientation.signs 1 0x3041))).map Grid.toRows)
private def box17503_4_gram1135_run32 : Option (Grid 11) := box17503_4_gram1135_run32Rows.map Grid.ofRows
private theorem box17503_4_gram1135_run32_eq : (box17503_4_gram1135_run24.bind (run row17503Orientation.signs 1 0x3041)) = box17503_4_gram1135_run32 := by decide +kernel

private theorem box17503_4_gram1135_run : box17503_4_gram1133_right.bind (run row17503Orientation.signs 33 0x3041438084104098849390524381503195a8928551a48493954354a14381a94182a093a853a851a850a891a484939183a94384a140a1a3814381a081508190318031) = box17503_4_gram1135_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x3041438084104098849390524381503195a8928551a48493954354a14381a94182a093a853a851a850a891a484939183a94384a140a1a3814381a081508190318031 box17503_4_gram1135_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x3041438084104098849390524381503195a8928551a48493954354a14381a94182a093a853a851a850a891a484939183a943 box17503_4_gram1135_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x3041438084104098849390524381503195a8928551a48493954354a14381a94182a0 box17503_4_gram1135_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x3041438084104098849390524381503195a8 box17503_4_gram1135_run24_eq (box17503_4_gram1135_run32_eq))))

def box17503_4_gram1135 : Tree 11 := .close 33 0x3041438084104098849390524381503195a8928551a48493954354a14381a94182a093a853a851a850a891a484939183a94384a140a1a3814381a081508190318031
private theorem box17503_4_gram1135_checked : box17503_4_gram1135.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1133_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1135_run (by decide +kernel)

def box17503_4_gram1133 : Tree 11 := .split 14 0x93a8a941918393a891a4a941918393a8a251a94151a4918354a151a8 1 8 (183961682953278) box17503_4_gram1134 box17503_4_gram1135
private theorem box17503_4_gram1133_checked : box17503_4_gram1133.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1129_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1133_run box17503_4_gram1133_left_eq box17503_4_gram1133_right_eq box17503_4_gram1134_checked box17503_4_gram1135_checked

def box17503_4_gram1129 : Tree 11 := .split 3 0x84a184a554a1 8 10 (-29759997443729) box17503_4_gram1130 box17503_4_gram1133
private theorem box17503_4_gram1129_checked : box17503_4_gram1129.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1128_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1129_run box17503_4_gram1129_left_eq box17503_4_gram1129_right_eq box17503_4_gram1130_checked box17503_4_gram1133_checked

private def box17503_4_gram1136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1128_right.bind (run row17503Orientation.signs 8 0x84a591a454a151a4918354a1a371a941))).map Grid.toRows)
private def box17503_4_gram1136_run0 : Option (Grid 11) := box17503_4_gram1136_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1136_run0_eq : (box17503_4_gram1128_right.bind (run row17503Orientation.signs 8 0x84a591a454a151a4918354a1a371a941)) = box17503_4_gram1136_run0 := by decide +kernel

private theorem box17503_4_gram1136_run : box17503_4_gram1128_right.bind (run row17503Orientation.signs 8 0x84a591a454a151a4918354a1a371a941) = box17503_4_gram1136_run0 :=
  box17503_4_gram1136_run0_eq

private def box17503_4_gram1136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1136_run0 0 0 8 10 (-29759997443729) false).map Grid.toRows)
private def box17503_4_gram1136_left : Option (Grid 11) := box17503_4_gram1136_leftRows.map Grid.ofRows
private theorem box17503_4_gram1136_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1136_run0 0 0 8 10 (-29759997443729) false = box17503_4_gram1136_left := by decide +kernel

private def box17503_4_gram1136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1136_run0 0 0 8 10 (-29759997443729) true).map Grid.toRows)
private def box17503_4_gram1136_right : Option (Grid 11) := box17503_4_gram1136_rightRows.map Grid.ofRows
private theorem box17503_4_gram1136_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1136_run0 0 0 8 10 (-29759997443729) true = box17503_4_gram1136_right := by decide +kernel

private def box17503_4_gram1137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1136_left.bind (run row17503Orientation.signs 8 0x95a8a94193a882a591a49183a251a94193a884a591a451a454a15081a94191a451a49183954354a1438193a853a851a884a1a941))).map Grid.toRows)
private def box17503_4_gram1137_run0 : Option (Grid 11) := box17503_4_gram1137_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1137_run0_eq : (box17503_4_gram1136_left.bind (run row17503Orientation.signs 8 0x95a8a94193a882a591a49183a251a94193a884a591a451a454a15081a94191a451a49183954354a1438193a853a851a884a1a941)) = box17503_4_gram1137_run0 := by decide +kernel

private def box17503_4_gram1137_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1137_run0.bind (run row17503Orientation.signs 8 0x95a8a94193a882a591a49183a251a94193a884a591a451a454a15081a94191a451a49183))).map Grid.toRows)
private def box17503_4_gram1137_run8 : Option (Grid 11) := box17503_4_gram1137_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1137_run8_eq : (box17503_4_gram1137_run0.bind (run row17503Orientation.signs 8 0x95a8a94193a882a591a49183a251a94193a884a591a451a454a15081a94191a451a49183)) = box17503_4_gram1137_run8 := by decide +kernel

private def box17503_4_gram1137_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1137_run8.bind (run row17503Orientation.signs 8 0x95a8a94193a882a591a49183a251a94193a884a5))).map Grid.toRows)
private def box17503_4_gram1137_run16 : Option (Grid 11) := box17503_4_gram1137_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1137_run16_eq : (box17503_4_gram1137_run8.bind (run row17503Orientation.signs 8 0x95a8a94193a882a591a49183a251a94193a884a5)) = box17503_4_gram1137_run16 := by decide +kernel

private def box17503_4_gram1137_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1137_run16.bind (run row17503Orientation.signs 2 0x95a8a941))).map Grid.toRows)
private def box17503_4_gram1137_run24 : Option (Grid 11) := box17503_4_gram1137_run24Rows.map Grid.ofRows
private theorem box17503_4_gram1137_run24_eq : (box17503_4_gram1137_run16.bind (run row17503Orientation.signs 2 0x95a8a941)) = box17503_4_gram1137_run24 := by decide +kernel

private theorem box17503_4_gram1137_run : box17503_4_gram1136_left.bind (run row17503Orientation.signs 26 0x95a8a94193a882a591a49183a251a94193a884a591a451a454a15081a94191a451a49183954354a1438193a853a851a884a1a941) = box17503_4_gram1137_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x95a8a94193a882a591a49183a251a94193a884a591a451a454a15081a94191a451a49183954354a1438193a853a851a884a1a941 box17503_4_gram1137_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x95a8a94193a882a591a49183a251a94193a884a591a451a454a15081a94191a451a49183 box17503_4_gram1137_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x95a8a94193a882a591a49183a251a94193a884a5 box17503_4_gram1137_run16_eq (box17503_4_gram1137_run24_eq)))

private def box17503_4_gram1137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1137_run24 0 0 1 8 (183961682953278) false).map Grid.toRows)
private def box17503_4_gram1137_left : Option (Grid 11) := box17503_4_gram1137_leftRows.map Grid.ofRows
private theorem box17503_4_gram1137_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1137_run24 0 0 1 8 (183961682953278) false = box17503_4_gram1137_left := by decide +kernel

private def box17503_4_gram1137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1137_run24 0 0 1 8 (183961682953278) true).map Grid.toRows)
private def box17503_4_gram1137_right : Option (Grid 11) := box17503_4_gram1137_rightRows.map Grid.ofRows
private theorem box17503_4_gram1137_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1137_run24 0 0 1 8 (183961682953278) true = box17503_4_gram1137_right := by decide +kernel

private def box17503_4_gram1138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1137_left.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a941a28091809130213095a832a8a09882a5829591a4a293a94390524381a2519031215095a893a892a851a850a882959285a94384a140a1a3814381a0818031))).map Grid.toRows)
private def box17503_4_gram1138_run0 : Option (Grid 11) := box17503_4_gram1138_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1138_run0_eq : (box17503_4_gram1137_left.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a941a28091809130213095a832a8a09882a5829591a4a293a94390524381a2519031215095a893a892a851a850a882959285a94384a140a1a3814381a0818031)) = box17503_4_gram1138_run0 := by decide +kernel

private def box17503_4_gram1138_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1138_run0.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a941a28091809130213095a832a8a09882a5829591a4a293a94390524381a2519031215095a893a892a851a850a88295))).map Grid.toRows)
private def box17503_4_gram1138_run8 : Option (Grid 11) := box17503_4_gram1138_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1138_run8_eq : (box17503_4_gram1138_run0.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a941a28091809130213095a832a8a09882a5829591a4a293a94390524381a2519031215095a893a892a851a850a88295)) = box17503_4_gram1138_run8 := by decide +kernel

private def box17503_4_gram1138_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1138_run8.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a941a28091809130213095a832a8a09882a5829591a4a293a94390524381a251))).map Grid.toRows)
private def box17503_4_gram1138_run16 : Option (Grid 11) := box17503_4_gram1138_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1138_run16_eq : (box17503_4_gram1138_run8.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a941a28091809130213095a832a8a09882a5829591a4a293a94390524381a251)) = box17503_4_gram1138_run16 := by decide +kernel

private def box17503_4_gram1138_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1138_run16.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a941a28091809130213095a832a8a098))).map Grid.toRows)
private def box17503_4_gram1138_run24 : Option (Grid 11) := box17503_4_gram1138_run24Rows.map Grid.ofRows
private theorem box17503_4_gram1138_run24_eq : (box17503_4_gram1138_run16.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a941a28091809130213095a832a8a098)) = box17503_4_gram1138_run24 := by decide +kernel

private def box17503_4_gram1138_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1138_run24.bind (run row17503Orientation.signs 5 0x8094409390a2905292a1))).map Grid.toRows)
private def box17503_4_gram1138_run32 : Option (Grid 11) := box17503_4_gram1138_run32Rows.map Grid.ofRows
private theorem box17503_4_gram1138_run32_eq : (box17503_4_gram1138_run24.bind (run row17503Orientation.signs 5 0x8094409390a2905292a1)) = box17503_4_gram1138_run32 := by decide +kernel

private theorem box17503_4_gram1138_run : box17503_4_gram1137_left.bind (run row17503Orientation.signs 37 0x8094409390a2905292a1a941a28091809130213095a832a8a09882a5829591a4a293a94390524381a2519031215095a893a892a851a850a882959285a94384a140a1a3814381a0818031) = box17503_4_gram1138_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x8094409390a2905292a1a941a28091809130213095a832a8a09882a5829591a4a293a94390524381a2519031215095a893a892a851a850a882959285a94384a140a1a3814381a0818031 box17503_4_gram1138_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x8094409390a2905292a1a941a28091809130213095a832a8a09882a5829591a4a293a94390524381a2519031215095a893a892a851a850a88295 box17503_4_gram1138_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x8094409390a2905292a1a941a28091809130213095a832a8a09882a5829591a4a293a94390524381a251 box17503_4_gram1138_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x8094409390a2905292a1a941a28091809130213095a832a8a098 box17503_4_gram1138_run24_eq (box17503_4_gram1138_run32_eq))))

def box17503_4_gram1138 : Tree 11 := .close 37 0x8094409390a2905292a1a941a28091809130213095a832a8a09882a5829591a4a293a94390524381a2519031215095a893a892a851a850a882959285a94384a140a1a3814381a0818031
private theorem box17503_4_gram1138_checked : box17503_4_gram1138.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1137_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1138_run (by decide +kernel)

private def box17503_4_gram1139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1137_right.bind (run row17503Orientation.signs 8 0x312032a921a5a293a9434381a251215093a8a94384a1a38143815081))).map Grid.toRows)
private def box17503_4_gram1139_run0 : Option (Grid 11) := box17503_4_gram1139_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1139_run0_eq : (box17503_4_gram1137_right.bind (run row17503Orientation.signs 8 0x312032a921a5a293a9434381a251215093a8a94384a1a38143815081)) = box17503_4_gram1139_run0 := by decide +kernel

private def box17503_4_gram1139_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1139_run0.bind (run row17503Orientation.signs 6 0x312032a921a5a293a9434381))).map Grid.toRows)
private def box17503_4_gram1139_run8 : Option (Grid 11) := box17503_4_gram1139_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1139_run8_eq : (box17503_4_gram1139_run0.bind (run row17503Orientation.signs 6 0x312032a921a5a293a9434381)) = box17503_4_gram1139_run8 := by decide +kernel

private theorem box17503_4_gram1139_run : box17503_4_gram1137_right.bind (run row17503Orientation.signs 14 0x312032a921a5a293a9434381a251215093a8a94384a1a38143815081) = box17503_4_gram1139_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x312032a921a5a293a9434381a251215093a8a94384a1a38143815081 box17503_4_gram1139_run0_eq (box17503_4_gram1139_run8_eq)

def box17503_4_gram1139 : Tree 11 := .close 14 0x312032a921a5a293a9434381a251215093a8a94384a1a38143815081
private theorem box17503_4_gram1139_checked : box17503_4_gram1139.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1137_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1139_run (by decide +kernel)

def box17503_4_gram1137 : Tree 11 := .split 26 0x95a8a94193a882a591a49183a251a94193a884a591a451a454a15081a94191a451a49183954354a1438193a853a851a884a1a941 1 8 (183961682953278) box17503_4_gram1138 box17503_4_gram1139
private theorem box17503_4_gram1137_checked : box17503_4_gram1137.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1136_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1137_run box17503_4_gram1137_left_eq box17503_4_gram1137_right_eq box17503_4_gram1138_checked box17503_4_gram1139_checked

private def box17503_4_gram1140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1136_right.bind (run row17503Orientation.signs 8 0x93a851a454a1a251a94191a451a4918354a1a941503193a884a591a451a4918354a1a94193a853a851a8))).map Grid.toRows)
private def box17503_4_gram1140_run0 : Option (Grid 11) := box17503_4_gram1140_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1140_run0_eq : (box17503_4_gram1136_right.bind (run row17503Orientation.signs 8 0x93a851a454a1a251a94191a451a4918354a1a941503193a884a591a451a4918354a1a94193a853a851a8)) = box17503_4_gram1140_run0 := by decide +kernel

private def box17503_4_gram1140_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1140_run0.bind (run row17503Orientation.signs 8 0x93a851a454a1a251a94191a451a4918354a1a941503193a884a5))).map Grid.toRows)
private def box17503_4_gram1140_run8 : Option (Grid 11) := box17503_4_gram1140_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1140_run8_eq : (box17503_4_gram1140_run0.bind (run row17503Orientation.signs 8 0x93a851a454a1a251a94191a451a4918354a1a941503193a884a5)) = box17503_4_gram1140_run8 := by decide +kernel

private def box17503_4_gram1140_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1140_run8.bind (run row17503Orientation.signs 5 0x93a851a454a1a251a941))).map Grid.toRows)
private def box17503_4_gram1140_run16 : Option (Grid 11) := box17503_4_gram1140_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1140_run16_eq : (box17503_4_gram1140_run8.bind (run row17503Orientation.signs 5 0x93a851a454a1a251a941)) = box17503_4_gram1140_run16 := by decide +kernel

private theorem box17503_4_gram1140_run : box17503_4_gram1136_right.bind (run row17503Orientation.signs 21 0x93a851a454a1a251a94191a451a4918354a1a941503193a884a591a451a4918354a1a94193a853a851a8) = box17503_4_gram1140_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x93a851a454a1a251a94191a451a4918354a1a941503193a884a591a451a4918354a1a94193a853a851a8 box17503_4_gram1140_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x93a851a454a1a251a94191a451a4918354a1a941503193a884a5 box17503_4_gram1140_run8_eq (box17503_4_gram1140_run16_eq))

private def box17503_4_gram1140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1140_run16 0 0 1 8 (183961682953278) false).map Grid.toRows)
private def box17503_4_gram1140_left : Option (Grid 11) := box17503_4_gram1140_leftRows.map Grid.ofRows
private theorem box17503_4_gram1140_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1140_run16 0 0 1 8 (183961682953278) false = box17503_4_gram1140_left := by decide +kernel

private def box17503_4_gram1140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1140_run16 0 0 1 8 (183961682953278) true).map Grid.toRows)
private def box17503_4_gram1140_right : Option (Grid 11) := box17503_4_gram1140_rightRows.map Grid.ofRows
private theorem box17503_4_gram1140_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1140_run16 0 0 1 8 (183961682953278) true = box17503_4_gram1140_right := by decide +kernel

private def box17503_4_gram1141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1140_left.bind (run row17503Orientation.signs 8 0xa8408410a0984098905295a89285a943954382a053a850a884a140a1a3814381a081508190318031))).map Grid.toRows)
private def box17503_4_gram1141_run0 : Option (Grid 11) := box17503_4_gram1141_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1141_run0_eq : (box17503_4_gram1140_left.bind (run row17503Orientation.signs 8 0xa8408410a0984098905295a89285a943954382a053a850a884a140a1a3814381a081508190318031)) = box17503_4_gram1141_run0 := by decide +kernel

private def box17503_4_gram1141_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1141_run0.bind (run row17503Orientation.signs 8 0xa8408410a0984098905295a89285a943954382a053a850a8))).map Grid.toRows)
private def box17503_4_gram1141_run8 : Option (Grid 11) := box17503_4_gram1141_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1141_run8_eq : (box17503_4_gram1141_run0.bind (run row17503Orientation.signs 8 0xa8408410a0984098905295a89285a943954382a053a850a8)) = box17503_4_gram1141_run8 := by decide +kernel

private def box17503_4_gram1141_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1141_run8.bind (run row17503Orientation.signs 4 0xa8408410a0984098))).map Grid.toRows)
private def box17503_4_gram1141_run16 : Option (Grid 11) := box17503_4_gram1141_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1141_run16_eq : (box17503_4_gram1141_run8.bind (run row17503Orientation.signs 4 0xa8408410a0984098)) = box17503_4_gram1141_run16 := by decide +kernel

private theorem box17503_4_gram1141_run : box17503_4_gram1140_left.bind (run row17503Orientation.signs 20 0xa8408410a0984098905295a89285a943954382a053a850a884a140a1a3814381a081508190318031) = box17503_4_gram1141_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa8408410a0984098905295a89285a943954382a053a850a884a140a1a3814381a081508190318031 box17503_4_gram1141_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa8408410a0984098905295a89285a943954382a053a850a8 box17503_4_gram1141_run8_eq (box17503_4_gram1141_run16_eq))

def box17503_4_gram1141 : Tree 11 := .close 20 0xa8408410a0984098905295a89285a943954382a053a850a884a140a1a3814381a081508190318031
private theorem box17503_4_gram1141_checked : box17503_4_gram1141.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1140_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1141_run (by decide +kernel)

private def box17503_4_gram1142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1140_right.bind (run row17503Orientation.signs 8 0x84208410421082a992a8409884a582a582958493a943905254a192a140a14381a251425190315031215095a893a851a891a48493a293a083a9439543a3814381a08150818031))).map Grid.toRows)
private def box17503_4_gram1142_run0 : Option (Grid 11) := box17503_4_gram1142_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1142_run0_eq : (box17503_4_gram1140_right.bind (run row17503Orientation.signs 8 0x84208410421082a992a8409884a582a582958493a943905254a192a140a14381a251425190315031215095a893a851a891a48493a293a083a9439543a3814381a08150818031)) = box17503_4_gram1142_run0 := by decide +kernel

private def box17503_4_gram1142_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1142_run0.bind (run row17503Orientation.signs 8 0x84208410421082a992a8409884a582a582958493a943905254a192a140a14381a251425190315031215095a893a851a891a48493a293))).map Grid.toRows)
private def box17503_4_gram1142_run8 : Option (Grid 11) := box17503_4_gram1142_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1142_run8_eq : (box17503_4_gram1142_run0.bind (run row17503Orientation.signs 8 0x84208410421082a992a8409884a582a582958493a943905254a192a140a14381a251425190315031215095a893a851a891a48493a293)) = box17503_4_gram1142_run8 := by decide +kernel

private def box17503_4_gram1142_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1142_run8.bind (run row17503Orientation.signs 8 0x84208410421082a992a8409884a582a582958493a943905254a192a140a14381a25142519031))).map Grid.toRows)
private def box17503_4_gram1142_run16 : Option (Grid 11) := box17503_4_gram1142_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1142_run16_eq : (box17503_4_gram1142_run8.bind (run row17503Orientation.signs 8 0x84208410421082a992a8409884a582a582958493a943905254a192a140a14381a25142519031)) = box17503_4_gram1142_run16 := by decide +kernel

private def box17503_4_gram1142_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1142_run16.bind (run row17503Orientation.signs 8 0x84208410421082a992a8409884a582a582958493a943))).map Grid.toRows)
private def box17503_4_gram1142_run24 : Option (Grid 11) := box17503_4_gram1142_run24Rows.map Grid.ofRows
private theorem box17503_4_gram1142_run24_eq : (box17503_4_gram1142_run16.bind (run row17503Orientation.signs 8 0x84208410421082a992a8409884a582a582958493a943)) = box17503_4_gram1142_run24 := by decide +kernel

private def box17503_4_gram1142_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1142_run24.bind (run row17503Orientation.signs 3 0x842084104210))).map Grid.toRows)
private def box17503_4_gram1142_run32 : Option (Grid 11) := box17503_4_gram1142_run32Rows.map Grid.ofRows
private theorem box17503_4_gram1142_run32_eq : (box17503_4_gram1142_run24.bind (run row17503Orientation.signs 3 0x842084104210)) = box17503_4_gram1142_run32 := by decide +kernel

private theorem box17503_4_gram1142_run : box17503_4_gram1140_right.bind (run row17503Orientation.signs 35 0x84208410421082a992a8409884a582a582958493a943905254a192a140a14381a251425190315031215095a893a851a891a48493a293a083a9439543a3814381a08150818031) = box17503_4_gram1142_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x84208410421082a992a8409884a582a582958493a943905254a192a140a14381a251425190315031215095a893a851a891a48493a293a083a9439543a3814381a08150818031 box17503_4_gram1142_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x84208410421082a992a8409884a582a582958493a943905254a192a140a14381a251425190315031215095a893a851a891a48493a293 box17503_4_gram1142_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x84208410421082a992a8409884a582a582958493a943905254a192a140a14381a25142519031 box17503_4_gram1142_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x84208410421082a992a8409884a582a582958493a943 box17503_4_gram1142_run24_eq (box17503_4_gram1142_run32_eq))))

def box17503_4_gram1142 : Tree 11 := .close 35 0x84208410421082a992a8409884a582a582958493a943905254a192a140a14381a251425190315031215095a893a851a891a48493a293a083a9439543a3814381a08150818031
private theorem box17503_4_gram1142_checked : box17503_4_gram1142.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1140_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1142_run (by decide +kernel)

def box17503_4_gram1140 : Tree 11 := .split 21 0x93a851a454a1a251a94191a451a4918354a1a941503193a884a591a451a4918354a1a94193a853a851a8 1 8 (183961682953278) box17503_4_gram1141 box17503_4_gram1142
private theorem box17503_4_gram1140_checked : box17503_4_gram1140.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1136_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1140_run box17503_4_gram1140_left_eq box17503_4_gram1140_right_eq box17503_4_gram1141_checked box17503_4_gram1142_checked

def box17503_4_gram1136 : Tree 11 := .split 8 0x84a591a454a151a4918354a1a371a941 8 10 (-29759997443729) box17503_4_gram1137 box17503_4_gram1140
private theorem box17503_4_gram1136_checked : box17503_4_gram1136.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1128_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1136_run box17503_4_gram1136_left_eq box17503_4_gram1136_right_eq box17503_4_gram1137_checked box17503_4_gram1140_checked

def box17503_4_gram1128 : Tree 11 := .split 5 0x938191a451a4918351a8 1 10 (157919275764189) box17503_4_gram1129 box17503_4_gram1136
private theorem box17503_4_gram1128_checked : box17503_4_gram1128.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1112_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1128_run box17503_4_gram1128_left_eq box17503_4_gram1128_right_eq box17503_4_gram1129_checked box17503_4_gram1136_checked

def box17503_4_gram1112 : Tree 11 := .split 0 0x0 1 8 (171556306646228) box17503_4_gram1113 box17503_4_gram1128
theorem box17503_4_gram1112_checked : box17503_4_gram1112.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1111_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1112_run box17503_4_gram1112_left_eq box17503_4_gram1112_right_eq box17503_4_gram1113_checked box17503_4_gram1128_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
