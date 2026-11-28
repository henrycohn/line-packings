module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

/-! # Gram checks for row 17503 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_14_gram1282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1244_right.bind (run row17503Orientation.signs 8 0x54a354a1519891a451a495a354a193814381a94153a8519891a451a4a371a94191a891a4718387a184a140a1a041a031))).map Grid.toRows)
private def box17503_14_gram1282_run0 : Option (Grid 11) := box17503_14_gram1282_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1282_run0_eq : (box17503_14_gram1244_right.bind (run row17503Orientation.signs 8 0x54a354a1519891a451a495a354a193814381a94153a8519891a451a4a371a94191a891a4718387a184a140a1a041a031)) = box17503_14_gram1282_run0 := by decide +kernel

private def box17503_14_gram1282_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1282_run0.bind (run row17503Orientation.signs 8 0x54a354a1519891a451a495a354a193814381a94153a8519891a451a4a371a941))).map Grid.toRows)
private def box17503_14_gram1282_run8 : Option (Grid 11) := box17503_14_gram1282_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1282_run8_eq : (box17503_14_gram1282_run0.bind (run row17503Orientation.signs 8 0x54a354a1519891a451a495a354a193814381a94153a8519891a451a4a371a941)) = box17503_14_gram1282_run8 := by decide +kernel

private def box17503_14_gram1282_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1282_run8.bind (run row17503Orientation.signs 8 0x54a354a1519891a451a495a354a19381))).map Grid.toRows)
private def box17503_14_gram1282_run16 : Option (Grid 11) := box17503_14_gram1282_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1282_run16_eq : (box17503_14_gram1282_run8.bind (run row17503Orientation.signs 8 0x54a354a1519891a451a495a354a19381)) = box17503_14_gram1282_run16 := by decide +kernel

private theorem box17503_14_gram1282_run : box17503_14_gram1244_right.bind (run row17503Orientation.signs 24 0x54a354a1519891a451a495a354a193814381a94153a8519891a451a4a371a94191a891a4718387a184a140a1a041a031) = box17503_14_gram1282_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x54a354a1519891a451a495a354a193814381a94153a8519891a451a4a371a94191a891a4718387a184a140a1a041a031 box17503_14_gram1282_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x54a354a1519891a451a495a354a193814381a94153a8519891a451a4a371a941 box17503_14_gram1282_run8_eq (box17503_14_gram1282_run16_eq))

private def box17503_14_gram1282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1282_run16 0 0 8 10 (-126695877778564) false).map Grid.toRows)
private def box17503_14_gram1282_left : Option (Grid 11) := box17503_14_gram1282_leftRows.map Grid.ofRows
private theorem box17503_14_gram1282_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1282_run16 0 0 8 10 (-126695877778564) false = box17503_14_gram1282_left := by decide +kernel

private def box17503_14_gram1282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1282_run16 0 0 8 10 (-126695877778564) true).map Grid.toRows)
private def box17503_14_gram1282_right : Option (Grid 11) := box17503_14_gram1282_rightRows.map Grid.ofRows
private theorem box17503_14_gram1282_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1282_run16 0 0 8 10 (-126695877778564) true = box17503_14_gram1282_right := by decide +kernel

private def box17503_14_gram1283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1282_left.bind (run row17503Orientation.signs 3 0x91a891a4a981))).map Grid.toRows)
private def box17503_14_gram1283_run0 : Option (Grid 11) := box17503_14_gram1283_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1283_run0_eq : (box17503_14_gram1282_left.bind (run row17503Orientation.signs 3 0x91a891a4a981)) = box17503_14_gram1283_run0 := by decide +kernel

private theorem box17503_14_gram1283_run : box17503_14_gram1282_left.bind (run row17503Orientation.signs 3 0x91a891a4a981) = box17503_14_gram1283_run0 :=
  box17503_14_gram1283_run0_eq

def box17503_14_gram1283 : Tree 11 := .close 3 0x91a891a4a981
private theorem box17503_14_gram1283_checked : box17503_14_gram1283.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1282_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1283_run (by decide +kernel)

private def box17503_14_gram1284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1282_right.bind (run row17503Orientation.signs 8 0x91a4a941903191a45043a94153a891a886a7))).map Grid.toRows)
private def box17503_14_gram1284_run0 : Option (Grid 11) := box17503_14_gram1284_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1284_run0_eq : (box17503_14_gram1282_right.bind (run row17503Orientation.signs 8 0x91a4a941903191a45043a94153a891a886a7)) = box17503_14_gram1284_run0 := by decide +kernel

private def box17503_14_gram1284_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1284_run0.bind (run row17503Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box17503_14_gram1284_run8 : Option (Grid 11) := box17503_14_gram1284_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1284_run8_eq : (box17503_14_gram1284_run0.bind (run row17503Orientation.signs 1 0x91a4)) = box17503_14_gram1284_run8 := by decide +kernel

private theorem box17503_14_gram1284_run : box17503_14_gram1282_right.bind (run row17503Orientation.signs 9 0x91a4a941903191a45043a94153a891a886a7) = box17503_14_gram1284_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x91a4a941903191a45043a94153a891a886a7 box17503_14_gram1284_run0_eq (box17503_14_gram1284_run8_eq)

private def box17503_14_gram1284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1284_run8 0 0 1 8 (128795131357800) false).map Grid.toRows)
private def box17503_14_gram1284_left : Option (Grid 11) := box17503_14_gram1284_leftRows.map Grid.ofRows
private theorem box17503_14_gram1284_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1284_run8 0 0 1 8 (128795131357800) false = box17503_14_gram1284_left := by decide +kernel

private def box17503_14_gram1284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1284_run8 0 0 1 8 (128795131357800) true).map Grid.toRows)
private def box17503_14_gram1284_right : Option (Grid 11) := box17503_14_gram1284_rightRows.map Grid.ofRows
private theorem box17503_14_gram1284_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1284_run8 0 0 1 8 (128795131357800) true = box17503_14_gram1284_right := by decide +kernel

private def box17503_14_gram1285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1284_left.bind (run row17503Orientation.signs 8 0x429664808671425151a4619454a39271648053a851986052978143814081a371849050a8718384a19381a08190818031))).map Grid.toRows)
private def box17503_14_gram1285_run0 : Option (Grid 11) := box17503_14_gram1285_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1285_run0_eq : (box17503_14_gram1284_left.bind (run row17503Orientation.signs 8 0x429664808671425151a4619454a39271648053a851986052978143814081a371849050a8718384a19381a08190818031)) = box17503_14_gram1285_run0 := by decide +kernel

private def box17503_14_gram1285_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1285_run0.bind (run row17503Orientation.signs 8 0x429664808671425151a4619454a39271648053a851986052978143814081a371))).map Grid.toRows)
private def box17503_14_gram1285_run8 : Option (Grid 11) := box17503_14_gram1285_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1285_run8_eq : (box17503_14_gram1285_run0.bind (run row17503Orientation.signs 8 0x429664808671425151a4619454a39271648053a851986052978143814081a371)) = box17503_14_gram1285_run8 := by decide +kernel

private def box17503_14_gram1285_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1285_run8.bind (run row17503Orientation.signs 8 0x429664808671425151a4619454a39271))).map Grid.toRows)
private def box17503_14_gram1285_run16 : Option (Grid 11) := box17503_14_gram1285_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1285_run16_eq : (box17503_14_gram1285_run8.bind (run row17503Orientation.signs 8 0x429664808671425151a4619454a39271)) = box17503_14_gram1285_run16 := by decide +kernel

private theorem box17503_14_gram1285_run : box17503_14_gram1284_left.bind (run row17503Orientation.signs 24 0x429664808671425151a4619454a39271648053a851986052978143814081a371849050a8718384a19381a08190818031) = box17503_14_gram1285_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x429664808671425151a4619454a39271648053a851986052978143814081a371849050a8718384a19381a08190818031 box17503_14_gram1285_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x429664808671425151a4619454a39271648053a851986052978143814081a371 box17503_14_gram1285_run8_eq (box17503_14_gram1285_run16_eq))

private def box17503_14_gram1285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1285_run16 0 0 1 10 (188337404563329) false).map Grid.toRows)
private def box17503_14_gram1285_left : Option (Grid 11) := box17503_14_gram1285_leftRows.map Grid.ofRows
private theorem box17503_14_gram1285_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1285_run16 0 0 1 10 (188337404563329) false = box17503_14_gram1285_left := by decide +kernel

private def box17503_14_gram1285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1285_run16 0 0 1 10 (188337404563329) true).map Grid.toRows)
private def box17503_14_gram1285_right : Option (Grid 11) := box17503_14_gram1285_rightRows.map Grid.ofRows
private theorem box17503_14_gram1285_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1285_run16 0 0 1 10 (188337404563329) true = box17503_14_gram1285_right := by decide +kernel

private def box17503_14_gram1286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1285_left.bind (run row17503Orientation.signs 8 0x9321918032402130432032a94296a28591a421a492a382a342a3a2539062605293814381a941923164802150324093a853a850a8519891a4608495a3504284a140a1a371a941a031))).map Grid.toRows)
private def box17503_14_gram1286_run0 : Option (Grid 11) := box17503_14_gram1286_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1286_run0_eq : (box17503_14_gram1285_left.bind (run row17503Orientation.signs 8 0x9321918032402130432032a94296a28591a421a492a382a342a3a2539062605293814381a941923164802150324093a853a850a8519891a4608495a3504284a140a1a371a941a031)) = box17503_14_gram1286_run0 := by decide +kernel

private def box17503_14_gram1286_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1286_run0.bind (run row17503Orientation.signs 8 0x9321918032402130432032a94296a28591a421a492a382a342a3a2539062605293814381a941923164802150324093a853a850a8519891a4))).map Grid.toRows)
private def box17503_14_gram1286_run8 : Option (Grid 11) := box17503_14_gram1286_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1286_run8_eq : (box17503_14_gram1286_run0.bind (run row17503Orientation.signs 8 0x9321918032402130432032a94296a28591a421a492a382a342a3a2539062605293814381a941923164802150324093a853a850a8519891a4)) = box17503_14_gram1286_run8 := by decide +kernel

private def box17503_14_gram1286_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1286_run8.bind (run row17503Orientation.signs 8 0x9321918032402130432032a94296a28591a421a492a382a342a3a2539062605293814381a9419231))).map Grid.toRows)
private def box17503_14_gram1286_run16 : Option (Grid 11) := box17503_14_gram1286_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1286_run16_eq : (box17503_14_gram1286_run8.bind (run row17503Orientation.signs 8 0x9321918032402130432032a94296a28591a421a492a382a342a3a2539062605293814381a9419231)) = box17503_14_gram1286_run16 := by decide +kernel

private def box17503_14_gram1286_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1286_run16.bind (run row17503Orientation.signs 8 0x9321918032402130432032a94296a28591a421a492a382a3))).map Grid.toRows)
private def box17503_14_gram1286_run24 : Option (Grid 11) := box17503_14_gram1286_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1286_run24_eq : (box17503_14_gram1286_run16.bind (run row17503Orientation.signs 8 0x9321918032402130432032a94296a28591a421a492a382a3)) = box17503_14_gram1286_run24 := by decide +kernel

private def box17503_14_gram1286_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1286_run24.bind (run row17503Orientation.signs 4 0x9321918032402130))).map Grid.toRows)
private def box17503_14_gram1286_run32 : Option (Grid 11) := box17503_14_gram1286_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1286_run32_eq : (box17503_14_gram1286_run24.bind (run row17503Orientation.signs 4 0x9321918032402130)) = box17503_14_gram1286_run32 := by decide +kernel

private theorem box17503_14_gram1286_run : box17503_14_gram1285_left.bind (run row17503Orientation.signs 36 0x9321918032402130432032a94296a28591a421a492a382a342a3a2539062605293814381a941923164802150324093a853a850a8519891a4608495a3504284a140a1a371a941a031) = box17503_14_gram1286_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x9321918032402130432032a94296a28591a421a492a382a342a3a2539062605293814381a941923164802150324093a853a850a8519891a4608495a3504284a140a1a371a941a031 box17503_14_gram1286_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x9321918032402130432032a94296a28591a421a492a382a342a3a2539062605293814381a941923164802150324093a853a850a8519891a4 box17503_14_gram1286_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x9321918032402130432032a94296a28591a421a492a382a342a3a2539062605293814381a9419231 box17503_14_gram1286_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x9321918032402130432032a94296a28591a421a492a382a3 box17503_14_gram1286_run24_eq (box17503_14_gram1286_run32_eq))))

def box17503_14_gram1286 : Tree 11 := .close 36 0x9321918032402130432032a94296a28591a421a492a382a342a3a2539062605293814381a941923164802150324093a853a850a8519891a4608495a3504284a140a1a371a941a031
private theorem box17503_14_gram1286_checked : box17503_14_gram1286.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1285_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1286_run (by decide +kernel)

private def box17503_14_gram1287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1285_right.bind (run row17503Orientation.signs 5 0xa085504240a1a081a031))).map Grid.toRows)
private def box17503_14_gram1287_run0 : Option (Grid 11) := box17503_14_gram1287_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1287_run0_eq : (box17503_14_gram1285_right.bind (run row17503Orientation.signs 5 0xa085504240a1a081a031)) = box17503_14_gram1287_run0 := by decide +kernel

private theorem box17503_14_gram1287_run : box17503_14_gram1285_right.bind (run row17503Orientation.signs 5 0xa085504240a1a081a031) = box17503_14_gram1287_run0 :=
  box17503_14_gram1287_run0_eq

def box17503_14_gram1287 : Tree 11 := .close 5 0xa085504240a1a081a031
private theorem box17503_14_gram1287_checked : box17503_14_gram1287.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1285_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1287_run (by decide +kernel)

def box17503_14_gram1285 : Tree 11 := .split 24 0x429664808671425151a4619454a39271648053a851986052978143814081a371849050a8718384a19381a08190818031 1 10 (188337404563329) box17503_14_gram1286 box17503_14_gram1287
private theorem box17503_14_gram1285_checked : box17503_14_gram1285.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1284_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1285_run box17503_14_gram1285_left_eq box17503_14_gram1285_right_eq box17503_14_gram1286_checked box17503_14_gram1287_checked

private def box17503_14_gram1288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1284_right.bind (run row17503Orientation.signs 8 0x9062605260819271976172619031215081a993a891a851a850a8a198619886a7618791a451a487a1a981a0818031))).map Grid.toRows)
private def box17503_14_gram1288_run0 : Option (Grid 11) := box17503_14_gram1288_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1288_run0_eq : (box17503_14_gram1284_right.bind (run row17503Orientation.signs 8 0x9062605260819271976172619031215081a993a891a851a850a8a198619886a7618791a451a487a1a981a0818031)) = box17503_14_gram1288_run0 := by decide +kernel

private def box17503_14_gram1288_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1288_run0.bind (run row17503Orientation.signs 8 0x9062605260819271976172619031215081a993a891a851a850a8a1986198))).map Grid.toRows)
private def box17503_14_gram1288_run8 : Option (Grid 11) := box17503_14_gram1288_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1288_run8_eq : (box17503_14_gram1288_run0.bind (run row17503Orientation.signs 8 0x9062605260819271976172619031215081a993a891a851a850a8a1986198)) = box17503_14_gram1288_run8 := by decide +kernel

private def box17503_14_gram1288_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1288_run8.bind (run row17503Orientation.signs 7 0x9062605260819271976172619031))).map Grid.toRows)
private def box17503_14_gram1288_run16 : Option (Grid 11) := box17503_14_gram1288_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1288_run16_eq : (box17503_14_gram1288_run8.bind (run row17503Orientation.signs 7 0x9062605260819271976172619031)) = box17503_14_gram1288_run16 := by decide +kernel

private theorem box17503_14_gram1288_run : box17503_14_gram1284_right.bind (run row17503Orientation.signs 23 0x9062605260819271976172619031215081a993a891a851a850a8a198619886a7618791a451a487a1a981a0818031) = box17503_14_gram1288_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x9062605260819271976172619031215081a993a891a851a850a8a198619886a7618791a451a487a1a981a0818031 box17503_14_gram1288_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x9062605260819271976172619031215081a993a891a851a850a8a1986198 box17503_14_gram1288_run8_eq (box17503_14_gram1288_run16_eq))

def box17503_14_gram1288 : Tree 11 := .close 23 0x9062605260819271976172619031215081a993a891a851a850a8a198619886a7618791a451a487a1a981a0818031
private theorem box17503_14_gram1288_checked : box17503_14_gram1288.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1284_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1288_run (by decide +kernel)

def box17503_14_gram1284 : Tree 11 := .split 9 0x91a4a941903191a45043a94153a891a886a7 1 8 (128795131357800) box17503_14_gram1285 box17503_14_gram1288
private theorem box17503_14_gram1284_checked : box17503_14_gram1284.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1282_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1284_run box17503_14_gram1284_left_eq box17503_14_gram1284_right_eq box17503_14_gram1285_checked box17503_14_gram1288_checked

def box17503_14_gram1282 : Tree 11 := .split 24 0x54a354a1519891a451a495a354a193814381a94153a8519891a451a4a371a94191a891a4718387a184a140a1a041a031 8 10 (-126695877778564) box17503_14_gram1283 box17503_14_gram1284
theorem box17503_14_gram1282_checked : box17503_14_gram1282.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1244_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1282_run box17503_14_gram1282_left_eq box17503_14_gram1282_right_eq box17503_14_gram1283_checked box17503_14_gram1284_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
