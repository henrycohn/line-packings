module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.Bounds

/-! # Gram checks for row 17503 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_5_gram1049_run : box17503_5_gram1048_left.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram1048_left :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram1048_left

private def box17503_5_gram1049_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1048_left 0 0 1 8 (122614586246532) false).map Grid.toRows)
private def box17503_5_gram1049_left : Option (Grid 11) := box17503_5_gram1049_leftRows.map Grid.ofRows
private theorem box17503_5_gram1049_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1048_left 0 0 1 8 (122614586246532) false = box17503_5_gram1049_left := by decide +kernel

private def box17503_5_gram1049_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1048_left 0 0 1 8 (122614586246532) true).map Grid.toRows)
private def box17503_5_gram1049_right : Option (Grid 11) := box17503_5_gram1049_rightRows.map Grid.ofRows
private theorem box17503_5_gram1049_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1048_left 0 0 1 8 (122614586246532) true = box17503_5_gram1049_right := by decide +kernel

private def box17503_5_gram1050_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1049_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_5_gram1050_run0 : Option (Grid 11) := box17503_5_gram1050_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1050_run0_eq : (box17503_5_gram1049_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_5_gram1050_run0 := by decide +kernel

private theorem box17503_5_gram1050_run : box17503_5_gram1049_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_5_gram1050_run0 :=
  box17503_5_gram1050_run0_eq

private def box17503_5_gram1050_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1050_run0 0 0 1 10 (184029020196662) false).map Grid.toRows)
private def box17503_5_gram1050_left : Option (Grid 11) := box17503_5_gram1050_leftRows.map Grid.ofRows
private theorem box17503_5_gram1050_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1050_run0 0 0 1 10 (184029020196662) false = box17503_5_gram1050_left := by decide +kernel

private def box17503_5_gram1050_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1050_run0 0 0 1 10 (184029020196662) true).map Grid.toRows)
private def box17503_5_gram1050_right : Option (Grid 11) := box17503_5_gram1050_rightRows.map Grid.ofRows
private theorem box17503_5_gram1050_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1050_run0 0 0 1 10 (184029020196662) true = box17503_5_gram1050_right := by decide +kernel

private def box17503_5_gram1051_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1050_left.bind (run row17503Orientation.signs 4 0x91a451a454a151a4))).map Grid.toRows)
private def box17503_5_gram1051_run0 : Option (Grid 11) := box17503_5_gram1051_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1051_run0_eq : (box17503_5_gram1050_left.bind (run row17503Orientation.signs 4 0x91a451a454a151a4)) = box17503_5_gram1051_run0 := by decide +kernel

private theorem box17503_5_gram1051_run : box17503_5_gram1050_left.bind (run row17503Orientation.signs 4 0x91a451a454a151a4) = box17503_5_gram1051_run0 :=
  box17503_5_gram1051_run0_eq

private def box17503_5_gram1051_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1051_run0 0 0 8 10 (-81885787159369) false).map Grid.toRows)
private def box17503_5_gram1051_left : Option (Grid 11) := box17503_5_gram1051_leftRows.map Grid.ofRows
private theorem box17503_5_gram1051_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1051_run0 0 0 8 10 (-81885787159369) false = box17503_5_gram1051_left := by decide +kernel

private def box17503_5_gram1051_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1051_run0 0 0 8 10 (-81885787159369) true).map Grid.toRows)
private def box17503_5_gram1051_right : Option (Grid 11) := box17503_5_gram1051_rightRows.map Grid.ofRows
private theorem box17503_5_gram1051_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1051_run0 0 0 8 10 (-81885787159369) true = box17503_5_gram1051_right := by decide +kernel

private theorem box17503_5_gram1052_run : box17503_5_gram1051_left.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram1051_left :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram1051_left

private def box17503_5_gram1052_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1051_left 0 0 1 8 (110250863233233) false).map Grid.toRows)
private def box17503_5_gram1052_left : Option (Grid 11) := box17503_5_gram1052_leftRows.map Grid.ofRows
private theorem box17503_5_gram1052_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1051_left 0 0 1 8 (110250863233233) false = box17503_5_gram1052_left := by decide +kernel

private def box17503_5_gram1052_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1051_left 0 0 1 8 (110250863233233) true).map Grid.toRows)
private def box17503_5_gram1052_right : Option (Grid 11) := box17503_5_gram1052_rightRows.map Grid.ofRows
private theorem box17503_5_gram1052_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1051_left 0 0 1 8 (110250863233233) true = box17503_5_gram1052_right := by decide +kernel

private def box17503_5_gram1053_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1052_left.bind (run row17503Orientation.signs 8 0x92a1a291a9212130321032a921a991a8a985a2859285a943954354a19381438182a0a250215053a851a850a8918484a1a981a381a0818031))).map Grid.toRows)
private def box17503_5_gram1053_run0 : Option (Grid 11) := box17503_5_gram1053_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1053_run0_eq : (box17503_5_gram1052_left.bind (run row17503Orientation.signs 8 0x92a1a291a9212130321032a921a991a8a985a2859285a943954354a19381438182a0a250215053a851a850a8918484a1a981a381a0818031)) = box17503_5_gram1053_run0 := by decide +kernel

private def box17503_5_gram1053_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1053_run0.bind (run row17503Orientation.signs 8 0x92a1a291a9212130321032a921a991a8a985a2859285a943954354a19381438182a0a250215053a8))).map Grid.toRows)
private def box17503_5_gram1053_run8 : Option (Grid 11) := box17503_5_gram1053_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1053_run8_eq : (box17503_5_gram1053_run0.bind (run row17503Orientation.signs 8 0x92a1a291a9212130321032a921a991a8a985a2859285a943954354a19381438182a0a250215053a8)) = box17503_5_gram1053_run8 := by decide +kernel

private def box17503_5_gram1053_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1053_run8.bind (run row17503Orientation.signs 8 0x92a1a291a9212130321032a921a991a8a985a2859285a943))).map Grid.toRows)
private def box17503_5_gram1053_run16 : Option (Grid 11) := box17503_5_gram1053_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1053_run16_eq : (box17503_5_gram1053_run8.bind (run row17503Orientation.signs 8 0x92a1a291a9212130321032a921a991a8a985a2859285a943)) = box17503_5_gram1053_run16 := by decide +kernel

private def box17503_5_gram1053_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1053_run16.bind (run row17503Orientation.signs 4 0x92a1a291a9212130))).map Grid.toRows)
private def box17503_5_gram1053_run24 : Option (Grid 11) := box17503_5_gram1053_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1053_run24_eq : (box17503_5_gram1053_run16.bind (run row17503Orientation.signs 4 0x92a1a291a9212130)) = box17503_5_gram1053_run24 := by decide +kernel

private theorem box17503_5_gram1053_run : box17503_5_gram1052_left.bind (run row17503Orientation.signs 28 0x92a1a291a9212130321032a921a991a8a985a2859285a943954354a19381438182a0a250215053a851a850a8918484a1a981a381a0818031) = box17503_5_gram1053_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x92a1a291a9212130321032a921a991a8a985a2859285a943954354a19381438182a0a250215053a851a850a8918484a1a981a381a0818031 box17503_5_gram1053_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x92a1a291a9212130321032a921a991a8a985a2859285a943954354a19381438182a0a250215053a8 box17503_5_gram1053_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x92a1a291a9212130321032a921a991a8a985a2859285a943 box17503_5_gram1053_run16_eq (box17503_5_gram1053_run24_eq)))

def box17503_5_gram1053 : Tree 11 := .close 28 0x92a1a291a9212130321032a921a991a8a985a2859285a943954354a19381438182a0a250215053a851a850a8918484a1a981a381a0818031
private theorem box17503_5_gram1053_checked : box17503_5_gram1053.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1052_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1053_run (by decide +kernel)

private def box17503_5_gram1054_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1052_right.bind (run row17503Orientation.signs 8 0x312032a921a993a8a28591a4a9439381438182a0a25091a850a891a484a1a981a381a0818031))).map Grid.toRows)
private def box17503_5_gram1054_run0 : Option (Grid 11) := box17503_5_gram1054_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1054_run0_eq : (box17503_5_gram1052_right.bind (run row17503Orientation.signs 8 0x312032a921a993a8a28591a4a9439381438182a0a25091a850a891a484a1a981a381a0818031)) = box17503_5_gram1054_run0 := by decide +kernel

private def box17503_5_gram1054_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1054_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8a28591a4a9439381438182a0a250))).map Grid.toRows)
private def box17503_5_gram1054_run8 : Option (Grid 11) := box17503_5_gram1054_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1054_run8_eq : (box17503_5_gram1054_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8a28591a4a9439381438182a0a250)) = box17503_5_gram1054_run8 := by decide +kernel

private def box17503_5_gram1054_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1054_run8.bind (run row17503Orientation.signs 3 0x312032a921a9))).map Grid.toRows)
private def box17503_5_gram1054_run16 : Option (Grid 11) := box17503_5_gram1054_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1054_run16_eq : (box17503_5_gram1054_run8.bind (run row17503Orientation.signs 3 0x312032a921a9)) = box17503_5_gram1054_run16 := by decide +kernel

private theorem box17503_5_gram1054_run : box17503_5_gram1052_right.bind (run row17503Orientation.signs 19 0x312032a921a993a8a28591a4a9439381438182a0a25091a850a891a484a1a981a381a0818031) = box17503_5_gram1054_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x312032a921a993a8a28591a4a9439381438182a0a25091a850a891a484a1a981a381a0818031 box17503_5_gram1054_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x312032a921a993a8a28591a4a9439381438182a0a250 box17503_5_gram1054_run8_eq (box17503_5_gram1054_run16_eq))

def box17503_5_gram1054 : Tree 11 := .close 19 0x312032a921a993a8a28591a4a9439381438182a0a25091a850a891a484a1a981a381a0818031
private theorem box17503_5_gram1054_checked : box17503_5_gram1054.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1052_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1054_run (by decide +kernel)

def box17503_5_gram1052 : Tree 11 := .split 0 0x0 1 8 (110250863233233) box17503_5_gram1053 box17503_5_gram1054
private theorem box17503_5_gram1052_checked : box17503_5_gram1052.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1051_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1052_run box17503_5_gram1052_left_eq box17503_5_gram1052_right_eq box17503_5_gram1053_checked box17503_5_gram1054_checked

private def box17503_5_gram1055_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1051_right.bind (run row17503Orientation.signs 8 0x9062a285928582a0a2859543605254a1438182a0a25053a851a850a884a1a3819381a081))).map Grid.toRows)
private def box17503_5_gram1055_run0 : Option (Grid 11) := box17503_5_gram1055_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1055_run0_eq : (box17503_5_gram1051_right.bind (run row17503Orientation.signs 8 0x9062a285928582a0a2859543605254a1438182a0a25053a851a850a884a1a3819381a081)) = box17503_5_gram1055_run0 := by decide +kernel

private def box17503_5_gram1055_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1055_run0.bind (run row17503Orientation.signs 8 0x9062a285928582a0a2859543605254a1438182a0))).map Grid.toRows)
private def box17503_5_gram1055_run8 : Option (Grid 11) := box17503_5_gram1055_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1055_run8_eq : (box17503_5_gram1055_run0.bind (run row17503Orientation.signs 8 0x9062a285928582a0a2859543605254a1438182a0)) = box17503_5_gram1055_run8 := by decide +kernel

private def box17503_5_gram1055_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1055_run8.bind (run row17503Orientation.signs 2 0x9062a285))).map Grid.toRows)
private def box17503_5_gram1055_run16 : Option (Grid 11) := box17503_5_gram1055_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1055_run16_eq : (box17503_5_gram1055_run8.bind (run row17503Orientation.signs 2 0x9062a285)) = box17503_5_gram1055_run16 := by decide +kernel

private theorem box17503_5_gram1055_run : box17503_5_gram1051_right.bind (run row17503Orientation.signs 18 0x9062a285928582a0a2859543605254a1438182a0a25053a851a850a884a1a3819381a081) = box17503_5_gram1055_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x9062a285928582a0a2859543605254a1438182a0a25053a851a850a884a1a3819381a081 box17503_5_gram1055_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x9062a285928582a0a2859543605254a1438182a0 box17503_5_gram1055_run8_eq (box17503_5_gram1055_run16_eq))

private def box17503_5_gram1055_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1055_run16 0 0 1 8 (110250863233233) false).map Grid.toRows)
private def box17503_5_gram1055_left : Option (Grid 11) := box17503_5_gram1055_leftRows.map Grid.ofRows
private theorem box17503_5_gram1055_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1055_run16 0 0 1 8 (110250863233233) false = box17503_5_gram1055_left := by decide +kernel

private def box17503_5_gram1055_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1055_run16 0 0 1 8 (110250863233233) true).map Grid.toRows)
private def box17503_5_gram1055_right : Option (Grid 11) := box17503_5_gram1055_rightRows.map Grid.ofRows
private theorem box17503_5_gram1055_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1055_run16 0 0 1 8 (110250863233233) true = box17503_5_gram1055_right := by decide +kernel

private def box17503_5_gram1056_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1055_left.bind (run row17503Orientation.signs 8 0x90a2905292a19081a94121a0918091849084908384a140a19381a0818031))).map Grid.toRows)
private def box17503_5_gram1056_run0 : Option (Grid 11) := box17503_5_gram1056_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1056_run0_eq : (box17503_5_gram1055_left.bind (run row17503Orientation.signs 8 0x90a2905292a19081a94121a0918091849084908384a140a19381a0818031)) = box17503_5_gram1056_run0 := by decide +kernel

private def box17503_5_gram1056_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1056_run0.bind (run row17503Orientation.signs 7 0x90a2905292a19081a94121a09180))).map Grid.toRows)
private def box17503_5_gram1056_run8 : Option (Grid 11) := box17503_5_gram1056_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1056_run8_eq : (box17503_5_gram1056_run0.bind (run row17503Orientation.signs 7 0x90a2905292a19081a94121a09180)) = box17503_5_gram1056_run8 := by decide +kernel

private theorem box17503_5_gram1056_run : box17503_5_gram1055_left.bind (run row17503Orientation.signs 15 0x90a2905292a19081a94121a0918091849084908384a140a19381a0818031) = box17503_5_gram1056_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x90a2905292a19081a94121a0918091849084908384a140a19381a0818031 box17503_5_gram1056_run0_eq (box17503_5_gram1056_run8_eq)

def box17503_5_gram1056 : Tree 11 := .close 15 0x90a2905292a19081a94121a0918091849084908384a140a19381a0818031
private theorem box17503_5_gram1056_checked : box17503_5_gram1056.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1055_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1056_run (by decide +kernel)

private def box17503_5_gram1057_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1055_right.bind (run row17503Orientation.signs 8 0x312032a921a993a8a985a285a94395439381438182a053a8918484a1a981a381a0818031))).map Grid.toRows)
private def box17503_5_gram1057_run0 : Option (Grid 11) := box17503_5_gram1057_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1057_run0_eq : (box17503_5_gram1055_right.bind (run row17503Orientation.signs 8 0x312032a921a993a8a985a285a94395439381438182a053a8918484a1a981a381a0818031)) = box17503_5_gram1057_run0 := by decide +kernel

private def box17503_5_gram1057_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1057_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8a985a285a943954393814381))).map Grid.toRows)
private def box17503_5_gram1057_run8 : Option (Grid 11) := box17503_5_gram1057_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1057_run8_eq : (box17503_5_gram1057_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8a985a285a943954393814381)) = box17503_5_gram1057_run8 := by decide +kernel

private def box17503_5_gram1057_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1057_run8.bind (run row17503Orientation.signs 2 0x312032a9))).map Grid.toRows)
private def box17503_5_gram1057_run16 : Option (Grid 11) := box17503_5_gram1057_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1057_run16_eq : (box17503_5_gram1057_run8.bind (run row17503Orientation.signs 2 0x312032a9)) = box17503_5_gram1057_run16 := by decide +kernel

private theorem box17503_5_gram1057_run : box17503_5_gram1055_right.bind (run row17503Orientation.signs 18 0x312032a921a993a8a985a285a94395439381438182a053a8918484a1a981a381a0818031) = box17503_5_gram1057_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x312032a921a993a8a985a285a94395439381438182a053a8918484a1a981a381a0818031 box17503_5_gram1057_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x312032a921a993a8a985a285a943954393814381 box17503_5_gram1057_run8_eq (box17503_5_gram1057_run16_eq))

def box17503_5_gram1057 : Tree 11 := .close 18 0x312032a921a993a8a985a285a94395439381438182a053a8918484a1a981a381a0818031
private theorem box17503_5_gram1057_checked : box17503_5_gram1057.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1055_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1057_run (by decide +kernel)

def box17503_5_gram1055 : Tree 11 := .split 18 0x9062a285928582a0a2859543605254a1438182a0a25053a851a850a884a1a3819381a081 1 8 (110250863233233) box17503_5_gram1056 box17503_5_gram1057
private theorem box17503_5_gram1055_checked : box17503_5_gram1055.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1051_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1055_run box17503_5_gram1055_left_eq box17503_5_gram1055_right_eq box17503_5_gram1056_checked box17503_5_gram1057_checked

def box17503_5_gram1051 : Tree 11 := .split 4 0x91a451a454a151a4 8 10 (-81885787159369) box17503_5_gram1052 box17503_5_gram1055
private theorem box17503_5_gram1051_checked : box17503_5_gram1051.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1050_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1051_run box17503_5_gram1051_left_eq box17503_5_gram1051_right_eq box17503_5_gram1052_checked box17503_5_gram1055_checked

private def box17503_5_gram1058_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1050_right.bind (run row17503Orientation.signs 7 0x91a450a454a151a440a1a041a031))).map Grid.toRows)
private def box17503_5_gram1058_run0 : Option (Grid 11) := box17503_5_gram1058_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1058_run0_eq : (box17503_5_gram1050_right.bind (run row17503Orientation.signs 7 0x91a450a454a151a440a1a041a031)) = box17503_5_gram1058_run0 := by decide +kernel

private theorem box17503_5_gram1058_run : box17503_5_gram1050_right.bind (run row17503Orientation.signs 7 0x91a450a454a151a440a1a041a031) = box17503_5_gram1058_run0 :=
  box17503_5_gram1058_run0_eq

private def box17503_5_gram1058_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1058_run0 0 0 8 10 (-81885787159369) false).map Grid.toRows)
private def box17503_5_gram1058_left : Option (Grid 11) := box17503_5_gram1058_leftRows.map Grid.ofRows
private theorem box17503_5_gram1058_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1058_run0 0 0 8 10 (-81885787159369) false = box17503_5_gram1058_left := by decide +kernel

private def box17503_5_gram1058_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1058_run0 0 0 8 10 (-81885787159369) true).map Grid.toRows)
private def box17503_5_gram1058_right : Option (Grid 11) := box17503_5_gram1058_rightRows.map Grid.ofRows
private theorem box17503_5_gram1058_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1058_run0 0 0 8 10 (-81885787159369) true = box17503_5_gram1058_right := by decide +kernel

private def box17503_5_gram1059_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1058_left.bind (run row17503Orientation.signs 8 0x6194612091a484a3a9439381438164806052a37153a891a850a886a791a490a4718387a184a1a981a381))).map Grid.toRows)
private def box17503_5_gram1059_run0 : Option (Grid 11) := box17503_5_gram1059_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1059_run0_eq : (box17503_5_gram1058_left.bind (run row17503Orientation.signs 8 0x6194612091a484a3a9439381438164806052a37153a891a850a886a791a490a4718387a184a1a981a381)) = box17503_5_gram1059_run0 := by decide +kernel

private def box17503_5_gram1059_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1059_run0.bind (run row17503Orientation.signs 8 0x6194612091a484a3a9439381438164806052a37153a891a850a8))).map Grid.toRows)
private def box17503_5_gram1059_run8 : Option (Grid 11) := box17503_5_gram1059_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1059_run8_eq : (box17503_5_gram1059_run0.bind (run row17503Orientation.signs 8 0x6194612091a484a3a9439381438164806052a37153a891a850a8)) = box17503_5_gram1059_run8 := by decide +kernel

private def box17503_5_gram1059_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1059_run8.bind (run row17503Orientation.signs 5 0x6194612091a484a3a943))).map Grid.toRows)
private def box17503_5_gram1059_run16 : Option (Grid 11) := box17503_5_gram1059_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1059_run16_eq : (box17503_5_gram1059_run8.bind (run row17503Orientation.signs 5 0x6194612091a484a3a943)) = box17503_5_gram1059_run16 := by decide +kernel

private theorem box17503_5_gram1059_run : box17503_5_gram1058_left.bind (run row17503Orientation.signs 21 0x6194612091a484a3a9439381438164806052a37153a891a850a886a791a490a4718387a184a1a981a381) = box17503_5_gram1059_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x6194612091a484a3a9439381438164806052a37153a891a850a886a791a490a4718387a184a1a981a381 box17503_5_gram1059_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x6194612091a484a3a9439381438164806052a37153a891a850a8 box17503_5_gram1059_run8_eq (box17503_5_gram1059_run16_eq))

private def box17503_5_gram1059_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1059_run16 0 0 1 8 (110250863233233) false).map Grid.toRows)
private def box17503_5_gram1059_left : Option (Grid 11) := box17503_5_gram1059_leftRows.map Grid.ofRows
private theorem box17503_5_gram1059_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1059_run16 0 0 1 8 (110250863233233) false = box17503_5_gram1059_left := by decide +kernel

private def box17503_5_gram1059_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1059_run16 0 0 1 8 (110250863233233) true).map Grid.toRows)
private def box17503_5_gram1059_right : Option (Grid 11) := box17503_5_gram1059_rightRows.map Grid.ofRows
private theorem box17503_5_gram1059_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1059_run16 0 0 1 8 (110250863233233) true = box17503_5_gram1059_right := by decide +kernel

private def box17503_5_gram1060_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1059_left.bind (run row17503Orientation.signs 8 0x906260529081927192312150652091a851a850a85198a98591a4608495a3a94384a140a19781a38193814381a0818031))).map Grid.toRows)
private def box17503_5_gram1060_run0 : Option (Grid 11) := box17503_5_gram1060_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1060_run0_eq : (box17503_5_gram1059_left.bind (run row17503Orientation.signs 8 0x906260529081927192312150652091a851a850a85198a98591a4608495a3a94384a140a19781a38193814381a0818031)) = box17503_5_gram1060_run0 := by decide +kernel

private def box17503_5_gram1060_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1060_run0.bind (run row17503Orientation.signs 8 0x906260529081927192312150652091a851a850a85198a98591a4608495a3a943))).map Grid.toRows)
private def box17503_5_gram1060_run8 : Option (Grid 11) := box17503_5_gram1060_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1060_run8_eq : (box17503_5_gram1060_run0.bind (run row17503Orientation.signs 8 0x906260529081927192312150652091a851a850a85198a98591a4608495a3a943)) = box17503_5_gram1060_run8 := by decide +kernel

private def box17503_5_gram1060_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1060_run8.bind (run row17503Orientation.signs 8 0x906260529081927192312150652091a8))).map Grid.toRows)
private def box17503_5_gram1060_run16 : Option (Grid 11) := box17503_5_gram1060_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1060_run16_eq : (box17503_5_gram1060_run8.bind (run row17503Orientation.signs 8 0x906260529081927192312150652091a8)) = box17503_5_gram1060_run16 := by decide +kernel

private theorem box17503_5_gram1060_run : box17503_5_gram1059_left.bind (run row17503Orientation.signs 24 0x906260529081927192312150652091a851a850a85198a98591a4608495a3a94384a140a19781a38193814381a0818031) = box17503_5_gram1060_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x906260529081927192312150652091a851a850a85198a98591a4608495a3a94384a140a19781a38193814381a0818031 box17503_5_gram1060_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x906260529081927192312150652091a851a850a85198a98591a4608495a3a943 box17503_5_gram1060_run8_eq (box17503_5_gram1060_run16_eq))

def box17503_5_gram1060 : Tree 11 := .close 24 0x906260529081927192312150652091a851a850a85198a98591a4608495a3a94384a140a19781a38193814381a0818031
private theorem box17503_5_gram1060_checked : box17503_5_gram1060.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1059_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1060_run (by decide +kernel)

private def box17503_5_gram1061_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1059_right.bind (run row17503Orientation.signs 8 0x90626052908192712150652097a891a851a850a85198a98591a4608495a384a37183a94387a184a140a1a38193814381a08186718031))).map Grid.toRows)
private def box17503_5_gram1061_run0 : Option (Grid 11) := box17503_5_gram1061_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1061_run0_eq : (box17503_5_gram1059_right.bind (run row17503Orientation.signs 8 0x90626052908192712150652097a891a851a850a85198a98591a4608495a384a37183a94387a184a140a1a38193814381a08186718031)) = box17503_5_gram1061_run0 := by decide +kernel

private def box17503_5_gram1061_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1061_run0.bind (run row17503Orientation.signs 8 0x90626052908192712150652097a891a851a850a85198a98591a4608495a384a37183a94387a1))).map Grid.toRows)
private def box17503_5_gram1061_run8 : Option (Grid 11) := box17503_5_gram1061_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1061_run8_eq : (box17503_5_gram1061_run0.bind (run row17503Orientation.signs 8 0x90626052908192712150652097a891a851a850a85198a98591a4608495a384a37183a94387a1)) = box17503_5_gram1061_run8 := by decide +kernel

private def box17503_5_gram1061_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1061_run8.bind (run row17503Orientation.signs 8 0x90626052908192712150652097a891a851a850a85198))).map Grid.toRows)
private def box17503_5_gram1061_run16 : Option (Grid 11) := box17503_5_gram1061_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1061_run16_eq : (box17503_5_gram1061_run8.bind (run row17503Orientation.signs 8 0x90626052908192712150652097a891a851a850a85198)) = box17503_5_gram1061_run16 := by decide +kernel

private def box17503_5_gram1061_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1061_run16.bind (run row17503Orientation.signs 3 0x906260529081))).map Grid.toRows)
private def box17503_5_gram1061_run24 : Option (Grid 11) := box17503_5_gram1061_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1061_run24_eq : (box17503_5_gram1061_run16.bind (run row17503Orientation.signs 3 0x906260529081)) = box17503_5_gram1061_run24 := by decide +kernel

private theorem box17503_5_gram1061_run : box17503_5_gram1059_right.bind (run row17503Orientation.signs 27 0x90626052908192712150652097a891a851a850a85198a98591a4608495a384a37183a94387a184a140a1a38193814381a08186718031) = box17503_5_gram1061_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x90626052908192712150652097a891a851a850a85198a98591a4608495a384a37183a94387a184a140a1a38193814381a08186718031 box17503_5_gram1061_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x90626052908192712150652097a891a851a850a85198a98591a4608495a384a37183a94387a1 box17503_5_gram1061_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x90626052908192712150652097a891a851a850a85198 box17503_5_gram1061_run16_eq (box17503_5_gram1061_run24_eq)))

def box17503_5_gram1061 : Tree 11 := .close 27 0x90626052908192712150652097a891a851a850a85198a98591a4608495a384a37183a94387a184a140a1a38193814381a08186718031
private theorem box17503_5_gram1061_checked : box17503_5_gram1061.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1059_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1061_run (by decide +kernel)

def box17503_5_gram1059 : Tree 11 := .split 21 0x6194612091a484a3a9439381438164806052a37153a891a850a886a791a490a4718387a184a1a981a381 1 8 (110250863233233) box17503_5_gram1060 box17503_5_gram1061
private theorem box17503_5_gram1059_checked : box17503_5_gram1059.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1058_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1059_run box17503_5_gram1059_left_eq box17503_5_gram1059_right_eq box17503_5_gram1060_checked box17503_5_gram1061_checked

private def box17503_5_gram1062_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1058_right.bind (run row17503Orientation.signs 8 0x91a4a98142a0a28582a0a25053a850a891a451a484a1a981a381a081))).map Grid.toRows)
private def box17503_5_gram1062_run0 : Option (Grid 11) := box17503_5_gram1062_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1062_run0_eq : (box17503_5_gram1058_right.bind (run row17503Orientation.signs 8 0x91a4a98142a0a28582a0a25053a850a891a451a484a1a981a381a081)) = box17503_5_gram1062_run0 := by decide +kernel

private def box17503_5_gram1062_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1062_run0.bind (run row17503Orientation.signs 6 0x91a4a98142a0a28582a0a250))).map Grid.toRows)
private def box17503_5_gram1062_run8 : Option (Grid 11) := box17503_5_gram1062_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1062_run8_eq : (box17503_5_gram1062_run0.bind (run row17503Orientation.signs 6 0x91a4a98142a0a28582a0a250)) = box17503_5_gram1062_run8 := by decide +kernel

private theorem box17503_5_gram1062_run : box17503_5_gram1058_right.bind (run row17503Orientation.signs 14 0x91a4a98142a0a28582a0a25053a850a891a451a484a1a981a381a081) = box17503_5_gram1062_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x91a4a98142a0a28582a0a25053a850a891a451a484a1a981a381a081 box17503_5_gram1062_run0_eq (box17503_5_gram1062_run8_eq)

private def box17503_5_gram1062_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1062_run8 0 0 1 8 (110250863233233) false).map Grid.toRows)
private def box17503_5_gram1062_left : Option (Grid 11) := box17503_5_gram1062_leftRows.map Grid.ofRows
private theorem box17503_5_gram1062_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1062_run8 0 0 1 8 (110250863233233) false = box17503_5_gram1062_left := by decide +kernel

private def box17503_5_gram1062_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1062_run8 0 0 1 8 (110250863233233) true).map Grid.toRows)
private def box17503_5_gram1062_right : Option (Grid 11) := box17503_5_gram1062_rightRows.map Grid.ofRows
private theorem box17503_5_gram1062_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1062_run8 0 0 1 8 (110250863233233) true = box17503_5_gram1062_right := by decide +kernel

private def box17503_5_gram1063_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1062_left.bind (run row17503Orientation.signs 8 0x9281824182318421823042302130321032a921a993a84298a985a285928591a495a3a943438182a0215093a853a851a850a8a94384a1a38193814381a08140818031))).map Grid.toRows)
private def box17503_5_gram1063_run0 : Option (Grid 11) := box17503_5_gram1063_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1063_run0_eq : (box17503_5_gram1062_left.bind (run row17503Orientation.signs 8 0x9281824182318421823042302130321032a921a993a84298a985a285928591a495a3a943438182a0215093a853a851a850a8a94384a1a38193814381a08140818031)) = box17503_5_gram1063_run0 := by decide +kernel

private def box17503_5_gram1063_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1063_run0.bind (run row17503Orientation.signs 8 0x9281824182318421823042302130321032a921a993a84298a985a285928591a495a3a943438182a0215093a853a851a850a8))).map Grid.toRows)
private def box17503_5_gram1063_run8 : Option (Grid 11) := box17503_5_gram1063_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1063_run8_eq : (box17503_5_gram1063_run0.bind (run row17503Orientation.signs 8 0x9281824182318421823042302130321032a921a993a84298a985a285928591a495a3a943438182a0215093a853a851a850a8)) = box17503_5_gram1063_run8 := by decide +kernel

private def box17503_5_gram1063_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1063_run8.bind (run row17503Orientation.signs 8 0x9281824182318421823042302130321032a921a993a84298a985a285928591a495a3))).map Grid.toRows)
private def box17503_5_gram1063_run16 : Option (Grid 11) := box17503_5_gram1063_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1063_run16_eq : (box17503_5_gram1063_run8.bind (run row17503Orientation.signs 8 0x9281824182318421823042302130321032a921a993a84298a985a285928591a495a3)) = box17503_5_gram1063_run16 := by decide +kernel

private def box17503_5_gram1063_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1063_run16.bind (run row17503Orientation.signs 8 0x9281824182318421823042302130321032a9))).map Grid.toRows)
private def box17503_5_gram1063_run24 : Option (Grid 11) := box17503_5_gram1063_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1063_run24_eq : (box17503_5_gram1063_run16.bind (run row17503Orientation.signs 8 0x9281824182318421823042302130321032a9)) = box17503_5_gram1063_run24 := by decide +kernel

private def box17503_5_gram1063_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1063_run24.bind (run row17503Orientation.signs 1 0x9281))).map Grid.toRows)
private def box17503_5_gram1063_run32 : Option (Grid 11) := box17503_5_gram1063_run32Rows.map Grid.ofRows
private theorem box17503_5_gram1063_run32_eq : (box17503_5_gram1063_run24.bind (run row17503Orientation.signs 1 0x9281)) = box17503_5_gram1063_run32 := by decide +kernel

private theorem box17503_5_gram1063_run : box17503_5_gram1062_left.bind (run row17503Orientation.signs 33 0x9281824182318421823042302130321032a921a993a84298a985a285928591a495a3a943438182a0215093a853a851a850a8a94384a1a38193814381a08140818031) = box17503_5_gram1063_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x9281824182318421823042302130321032a921a993a84298a985a285928591a495a3a943438182a0215093a853a851a850a8a94384a1a38193814381a08140818031 box17503_5_gram1063_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x9281824182318421823042302130321032a921a993a84298a985a285928591a495a3a943438182a0215093a853a851a850a8 box17503_5_gram1063_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x9281824182318421823042302130321032a921a993a84298a985a285928591a495a3 box17503_5_gram1063_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x9281824182318421823042302130321032a9 box17503_5_gram1063_run24_eq (box17503_5_gram1063_run32_eq))))

def box17503_5_gram1063 : Tree 11 := .close 33 0x9281824182318421823042302130321032a921a993a84298a985a285928591a495a3a943438182a0215093a853a851a850a8a94384a1a38193814381a08140818031
private theorem box17503_5_gram1063_checked : box17503_5_gram1063.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1062_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1063_run (by decide +kernel)

private def box17503_5_gram1064_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1062_right.bind (run row17503Orientation.signs 8 0x321032a921a993a891a8a985a28591a495a392a3a9439381438182a0a98591a495a3a94384a1a381938143818031))).map Grid.toRows)
private def box17503_5_gram1064_run0 : Option (Grid 11) := box17503_5_gram1064_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1064_run0_eq : (box17503_5_gram1062_right.bind (run row17503Orientation.signs 8 0x321032a921a993a891a8a985a28591a495a392a3a9439381438182a0a98591a495a3a94384a1a381938143818031)) = box17503_5_gram1064_run0 := by decide +kernel

private def box17503_5_gram1064_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1064_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a891a8a985a28591a495a392a3a9439381438182a0a985))).map Grid.toRows)
private def box17503_5_gram1064_run8 : Option (Grid 11) := box17503_5_gram1064_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1064_run8_eq : (box17503_5_gram1064_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a891a8a985a28591a495a392a3a9439381438182a0a985)) = box17503_5_gram1064_run8 := by decide +kernel

private def box17503_5_gram1064_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1064_run8.bind (run row17503Orientation.signs 7 0x321032a921a993a891a8a985a285))).map Grid.toRows)
private def box17503_5_gram1064_run16 : Option (Grid 11) := box17503_5_gram1064_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1064_run16_eq : (box17503_5_gram1064_run8.bind (run row17503Orientation.signs 7 0x321032a921a993a891a8a985a285)) = box17503_5_gram1064_run16 := by decide +kernel

private theorem box17503_5_gram1064_run : box17503_5_gram1062_right.bind (run row17503Orientation.signs 23 0x321032a921a993a891a8a985a28591a495a392a3a9439381438182a0a98591a495a3a94384a1a381938143818031) = box17503_5_gram1064_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x321032a921a993a891a8a985a28591a495a392a3a9439381438182a0a98591a495a3a94384a1a381938143818031 box17503_5_gram1064_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x321032a921a993a891a8a985a28591a495a392a3a9439381438182a0a985 box17503_5_gram1064_run8_eq (box17503_5_gram1064_run16_eq))

def box17503_5_gram1064 : Tree 11 := .close 23 0x321032a921a993a891a8a985a28591a495a392a3a9439381438182a0a98591a495a3a94384a1a381938143818031
private theorem box17503_5_gram1064_checked : box17503_5_gram1064.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1062_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1064_run (by decide +kernel)

def box17503_5_gram1062 : Tree 11 := .split 14 0x91a4a98142a0a28582a0a25053a850a891a451a484a1a981a381a081 1 8 (110250863233233) box17503_5_gram1063 box17503_5_gram1064
private theorem box17503_5_gram1062_checked : box17503_5_gram1062.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1058_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1062_run box17503_5_gram1062_left_eq box17503_5_gram1062_right_eq box17503_5_gram1063_checked box17503_5_gram1064_checked

def box17503_5_gram1058 : Tree 11 := .split 7 0x91a450a454a151a440a1a041a031 8 10 (-81885787159369) box17503_5_gram1059 box17503_5_gram1062
private theorem box17503_5_gram1058_checked : box17503_5_gram1058.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1050_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1058_run box17503_5_gram1058_left_eq box17503_5_gram1058_right_eq box17503_5_gram1059_checked box17503_5_gram1062_checked

def box17503_5_gram1050 : Tree 11 := .split 1 0x8031 1 10 (184029020196662) box17503_5_gram1051 box17503_5_gram1058
private theorem box17503_5_gram1050_checked : box17503_5_gram1050.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1049_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1050_run box17503_5_gram1050_left_eq box17503_5_gram1050_right_eq box17503_5_gram1051_checked box17503_5_gram1058_checked

private def box17503_5_gram1065_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1049_right.bind (run row17503Orientation.signs 8 0x91a4a98153a891a454a14381a371a94191a851a851a4718387a18031))).map Grid.toRows)
private def box17503_5_gram1065_run0 : Option (Grid 11) := box17503_5_gram1065_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1065_run0_eq : (box17503_5_gram1049_right.bind (run row17503Orientation.signs 8 0x91a4a98153a891a454a14381a371a94191a851a851a4718387a18031)) = box17503_5_gram1065_run0 := by decide +kernel

private def box17503_5_gram1065_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1065_run0.bind (run row17503Orientation.signs 6 0x91a4a98153a891a454a14381))).map Grid.toRows)
private def box17503_5_gram1065_run8 : Option (Grid 11) := box17503_5_gram1065_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1065_run8_eq : (box17503_5_gram1065_run0.bind (run row17503Orientation.signs 6 0x91a4a98153a891a454a14381)) = box17503_5_gram1065_run8 := by decide +kernel

private theorem box17503_5_gram1065_run : box17503_5_gram1049_right.bind (run row17503Orientation.signs 14 0x91a4a98153a891a454a14381a371a94191a851a851a4718387a18031) = box17503_5_gram1065_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x91a4a98153a891a454a14381a371a94191a851a851a4718387a18031 box17503_5_gram1065_run0_eq (box17503_5_gram1065_run8_eq)

private def box17503_5_gram1065_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1065_run8 0 0 1 10 (184029020196662) false).map Grid.toRows)
private def box17503_5_gram1065_left : Option (Grid 11) := box17503_5_gram1065_leftRows.map Grid.ofRows
private theorem box17503_5_gram1065_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1065_run8 0 0 1 10 (184029020196662) false = box17503_5_gram1065_left := by decide +kernel

private def box17503_5_gram1065_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1065_run8 0 0 1 10 (184029020196662) true).map Grid.toRows)
private def box17503_5_gram1065_right : Option (Grid 11) := box17503_5_gram1065_rightRows.map Grid.ofRows
private theorem box17503_5_gram1065_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1065_run8 0 0 1 10 (184029020196662) true = box17503_5_gram1065_right := by decide +kernel

private def box17503_5_gram1066_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1065_left.bind (run row17503Orientation.signs 8 0x504354a1a9819381438184a140a1a031))).map Grid.toRows)
private def box17503_5_gram1066_run0 : Option (Grid 11) := box17503_5_gram1066_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1066_run0_eq : (box17503_5_gram1065_left.bind (run row17503Orientation.signs 8 0x504354a1a9819381438184a140a1a031)) = box17503_5_gram1066_run0 := by decide +kernel

private theorem box17503_5_gram1066_run : box17503_5_gram1065_left.bind (run row17503Orientation.signs 8 0x504354a1a9819381438184a140a1a031) = box17503_5_gram1066_run0 :=
  box17503_5_gram1066_run0_eq

private def box17503_5_gram1066_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1066_run0 0 0 8 10 (-81885787159369) false).map Grid.toRows)
private def box17503_5_gram1066_left : Option (Grid 11) := box17503_5_gram1066_leftRows.map Grid.ofRows
private theorem box17503_5_gram1066_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1066_run0 0 0 8 10 (-81885787159369) false = box17503_5_gram1066_left := by decide +kernel

private def box17503_5_gram1066_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1066_run0 0 0 8 10 (-81885787159369) true).map Grid.toRows)
private def box17503_5_gram1066_right : Option (Grid 11) := box17503_5_gram1066_rightRows.map Grid.ofRows
private theorem box17503_5_gram1066_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1066_run0 0 0 8 10 (-81885787159369) true = box17503_5_gram1066_right := by decide +kernel

private def box17503_5_gram1067_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1066_left.bind (run row17503Orientation.signs 8 0x3190931091a4905293819271a94192319031215095a8519891a451a4a94191a8a98591a495a397819381a371a94153a891a850a891a4718387a1a981a081))).map Grid.toRows)
private def box17503_5_gram1067_run0 : Option (Grid 11) := box17503_5_gram1067_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1067_run0_eq : (box17503_5_gram1066_left.bind (run row17503Orientation.signs 8 0x3190931091a4905293819271a94192319031215095a8519891a451a4a94191a8a98591a495a397819381a371a94153a891a850a891a4718387a1a981a081)) = box17503_5_gram1067_run0 := by decide +kernel

private def box17503_5_gram1067_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1067_run0.bind (run row17503Orientation.signs 8 0x3190931091a4905293819271a94192319031215095a8519891a451a4a94191a8a98591a495a397819381a371a941))).map Grid.toRows)
private def box17503_5_gram1067_run8 : Option (Grid 11) := box17503_5_gram1067_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1067_run8_eq : (box17503_5_gram1067_run0.bind (run row17503Orientation.signs 8 0x3190931091a4905293819271a94192319031215095a8519891a451a4a94191a8a98591a495a397819381a371a941)) = box17503_5_gram1067_run8 := by decide +kernel

private def box17503_5_gram1067_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1067_run8.bind (run row17503Orientation.signs 8 0x3190931091a4905293819271a94192319031215095a8519891a451a4a941))).map Grid.toRows)
private def box17503_5_gram1067_run16 : Option (Grid 11) := box17503_5_gram1067_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1067_run16_eq : (box17503_5_gram1067_run8.bind (run row17503Orientation.signs 8 0x3190931091a4905293819271a94192319031215095a8519891a451a4a941)) = box17503_5_gram1067_run16 := by decide +kernel

private def box17503_5_gram1067_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1067_run16.bind (run row17503Orientation.signs 7 0x3190931091a4905293819271a941))).map Grid.toRows)
private def box17503_5_gram1067_run24 : Option (Grid 11) := box17503_5_gram1067_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1067_run24_eq : (box17503_5_gram1067_run16.bind (run row17503Orientation.signs 7 0x3190931091a4905293819271a941)) = box17503_5_gram1067_run24 := by decide +kernel

private theorem box17503_5_gram1067_run : box17503_5_gram1066_left.bind (run row17503Orientation.signs 31 0x3190931091a4905293819271a94192319031215095a8519891a451a4a94191a8a98591a495a397819381a371a94153a891a850a891a4718387a1a981a081) = box17503_5_gram1067_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x3190931091a4905293819271a94192319031215095a8519891a451a4a94191a8a98591a495a397819381a371a94153a891a850a891a4718387a1a981a081 box17503_5_gram1067_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x3190931091a4905293819271a94192319031215095a8519891a451a4a94191a8a98591a495a397819381a371a941 box17503_5_gram1067_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x3190931091a4905293819271a94192319031215095a8519891a451a4a941 box17503_5_gram1067_run16_eq (box17503_5_gram1067_run24_eq)))

def box17503_5_gram1067 : Tree 11 := .close 31 0x3190931091a4905293819271a94192319031215095a8519891a451a4a94191a8a98591a495a397819381a371a94153a891a850a891a4718387a1a981a081
private theorem box17503_5_gram1067_checked : box17503_5_gram1067.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1066_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1067_run (by decide +kernel)

private def box17503_5_gram1068_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1066_right.bind (run row17503Orientation.signs 6 0x91a484a3a943438184a39031))).map Grid.toRows)
private def box17503_5_gram1068_run0 : Option (Grid 11) := box17503_5_gram1068_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1068_run0_eq : (box17503_5_gram1066_right.bind (run row17503Orientation.signs 6 0x91a484a3a943438184a39031)) = box17503_5_gram1068_run0 := by decide +kernel

private theorem box17503_5_gram1068_run : box17503_5_gram1066_right.bind (run row17503Orientation.signs 6 0x91a484a3a943438184a39031) = box17503_5_gram1068_run0 :=
  box17503_5_gram1068_run0_eq

private def box17503_5_gram1068_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1068_run0 0 0 1 8 (134978309259830) false).map Grid.toRows)
private def box17503_5_gram1068_left : Option (Grid 11) := box17503_5_gram1068_leftRows.map Grid.ofRows
private theorem box17503_5_gram1068_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1068_run0 0 0 1 8 (134978309259830) false = box17503_5_gram1068_left := by decide +kernel

private def box17503_5_gram1068_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1068_run0 0 0 1 8 (134978309259830) true).map Grid.toRows)
private def box17503_5_gram1068_right : Option (Grid 11) := box17503_5_gram1068_rightRows.map Grid.ofRows
private theorem box17503_5_gram1068_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1068_run0 0 0 1 8 (134978309259830) true = box17503_5_gram1068_right := by decide +kernel

private def box17503_5_gram1069_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1068_left.bind (run row17503Orientation.signs 8 0x321032a921988295a285928591a4a943438182a0a25095a893a850a8a98595a3a94384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_5_gram1069_run0 : Option (Grid 11) := box17503_5_gram1069_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1069_run0_eq : (box17503_5_gram1068_left.bind (run row17503Orientation.signs 8 0x321032a921988295a285928591a4a943438182a0a25095a893a850a8a98595a3a94384a1a38193814381a0818031)) = box17503_5_gram1069_run0 := by decide +kernel

private def box17503_5_gram1069_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1069_run0.bind (run row17503Orientation.signs 8 0x321032a921988295a285928591a4a943438182a0a25095a893a850a8a985))).map Grid.toRows)
private def box17503_5_gram1069_run8 : Option (Grid 11) := box17503_5_gram1069_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1069_run8_eq : (box17503_5_gram1069_run0.bind (run row17503Orientation.signs 8 0x321032a921988295a285928591a4a943438182a0a25095a893a850a8a985)) = box17503_5_gram1069_run8 := by decide +kernel

private def box17503_5_gram1069_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1069_run8.bind (run row17503Orientation.signs 7 0x321032a921988295a285928591a4))).map Grid.toRows)
private def box17503_5_gram1069_run16 : Option (Grid 11) := box17503_5_gram1069_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1069_run16_eq : (box17503_5_gram1069_run8.bind (run row17503Orientation.signs 7 0x321032a921988295a285928591a4)) = box17503_5_gram1069_run16 := by decide +kernel

private theorem box17503_5_gram1069_run : box17503_5_gram1068_left.bind (run row17503Orientation.signs 23 0x321032a921988295a285928591a4a943438182a0a25095a893a850a8a98595a3a94384a1a38193814381a0818031) = box17503_5_gram1069_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x321032a921988295a285928591a4a943438182a0a25095a893a850a8a98595a3a94384a1a38193814381a0818031 box17503_5_gram1069_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x321032a921988295a285928591a4a943438182a0a25095a893a850a8a985 box17503_5_gram1069_run8_eq (box17503_5_gram1069_run16_eq))

def box17503_5_gram1069 : Tree 11 := .close 23 0x321032a921988295a285928591a4a943438182a0a25095a893a850a8a98595a3a94384a1a38193814381a0818031
private theorem box17503_5_gram1069_checked : box17503_5_gram1069.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1068_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1069_run (by decide +kernel)

private def box17503_5_gram1070_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1068_right.bind (run row17503Orientation.signs 8 0x31909180931093a891a4a9439052938143819081a37192719231215097a895a893a891a851a850a8a98591a451a495a384a354a37183a94387a184a1a38193814381a0818031))).map Grid.toRows)
private def box17503_5_gram1070_run0 : Option (Grid 11) := box17503_5_gram1070_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1070_run0_eq : (box17503_5_gram1068_right.bind (run row17503Orientation.signs 8 0x31909180931093a891a4a9439052938143819081a37192719231215097a895a893a891a851a850a8a98591a451a495a384a354a37183a94387a184a1a38193814381a0818031)) = box17503_5_gram1070_run0 := by decide +kernel

private def box17503_5_gram1070_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1070_run0.bind (run row17503Orientation.signs 8 0x31909180931093a891a4a9439052938143819081a37192719231215097a895a893a891a851a850a8a98591a451a495a384a354a37183))).map Grid.toRows)
private def box17503_5_gram1070_run8 : Option (Grid 11) := box17503_5_gram1070_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1070_run8_eq : (box17503_5_gram1070_run0.bind (run row17503Orientation.signs 8 0x31909180931093a891a4a9439052938143819081a37192719231215097a895a893a891a851a850a8a98591a451a495a384a354a37183)) = box17503_5_gram1070_run8 := by decide +kernel

private def box17503_5_gram1070_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1070_run8.bind (run row17503Orientation.signs 8 0x31909180931093a891a4a9439052938143819081a37192719231215097a895a893a891a851a8))).map Grid.toRows)
private def box17503_5_gram1070_run16 : Option (Grid 11) := box17503_5_gram1070_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1070_run16_eq : (box17503_5_gram1070_run8.bind (run row17503Orientation.signs 8 0x31909180931093a891a4a9439052938143819081a37192719231215097a895a893a891a851a8)) = box17503_5_gram1070_run16 := by decide +kernel

private def box17503_5_gram1070_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1070_run16.bind (run row17503Orientation.signs 8 0x31909180931093a891a4a9439052938143819081a371))).map Grid.toRows)
private def box17503_5_gram1070_run24 : Option (Grid 11) := box17503_5_gram1070_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1070_run24_eq : (box17503_5_gram1070_run16.bind (run row17503Orientation.signs 8 0x31909180931093a891a4a9439052938143819081a371)) = box17503_5_gram1070_run24 := by decide +kernel

private def box17503_5_gram1070_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1070_run24.bind (run row17503Orientation.signs 3 0x319091809310))).map Grid.toRows)
private def box17503_5_gram1070_run32 : Option (Grid 11) := box17503_5_gram1070_run32Rows.map Grid.ofRows
private theorem box17503_5_gram1070_run32_eq : (box17503_5_gram1070_run24.bind (run row17503Orientation.signs 3 0x319091809310)) = box17503_5_gram1070_run32 := by decide +kernel

private theorem box17503_5_gram1070_run : box17503_5_gram1068_right.bind (run row17503Orientation.signs 35 0x31909180931093a891a4a9439052938143819081a37192719231215097a895a893a891a851a850a8a98591a451a495a384a354a37183a94387a184a1a38193814381a0818031) = box17503_5_gram1070_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x31909180931093a891a4a9439052938143819081a37192719231215097a895a893a891a851a850a8a98591a451a495a384a354a37183a94387a184a1a38193814381a0818031 box17503_5_gram1070_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x31909180931093a891a4a9439052938143819081a37192719231215097a895a893a891a851a850a8a98591a451a495a384a354a37183 box17503_5_gram1070_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x31909180931093a891a4a9439052938143819081a37192719231215097a895a893a891a851a8 box17503_5_gram1070_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x31909180931093a891a4a9439052938143819081a371 box17503_5_gram1070_run24_eq (box17503_5_gram1070_run32_eq))))

def box17503_5_gram1070 : Tree 11 := .close 35 0x31909180931093a891a4a9439052938143819081a37192719231215097a895a893a891a851a850a8a98591a451a495a384a354a37183a94387a184a1a38193814381a0818031
private theorem box17503_5_gram1070_checked : box17503_5_gram1070.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1068_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1070_run (by decide +kernel)

def box17503_5_gram1068 : Tree 11 := .split 6 0x91a484a3a943438184a39031 1 8 (134978309259830) box17503_5_gram1069 box17503_5_gram1070
private theorem box17503_5_gram1068_checked : box17503_5_gram1068.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1066_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1068_run box17503_5_gram1068_left_eq box17503_5_gram1068_right_eq box17503_5_gram1069_checked box17503_5_gram1070_checked

def box17503_5_gram1066 : Tree 11 := .split 8 0x504354a1a9819381438184a140a1a031 8 10 (-81885787159369) box17503_5_gram1067 box17503_5_gram1068
private theorem box17503_5_gram1066_checked : box17503_5_gram1066.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1065_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1066_run box17503_5_gram1066_left_eq box17503_5_gram1066_right_eq box17503_5_gram1067_checked box17503_5_gram1068_checked

private def box17503_5_gram1071_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1065_right.bind (run row17503Orientation.signs 8 0x5042429692714251923164802150321091a85198a98591a451a495a354a3a9436052978193814381a371215053a891a851a850a886a791a451a450a454a3718387a184a140a1a981a081a371a031))).map Grid.toRows)
private def box17503_5_gram1071_run0 : Option (Grid 11) := box17503_5_gram1071_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1071_run0_eq : (box17503_5_gram1065_right.bind (run row17503Orientation.signs 8 0x5042429692714251923164802150321091a85198a98591a451a495a354a3a9436052978193814381a371215053a891a851a850a886a791a451a450a454a3718387a184a140a1a981a081a371a031)) = box17503_5_gram1071_run0 := by decide +kernel

private def box17503_5_gram1071_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1071_run0.bind (run row17503Orientation.signs 8 0x5042429692714251923164802150321091a85198a98591a451a495a354a3a9436052978193814381a371215053a891a851a850a886a791a451a450a454a3))).map Grid.toRows)
private def box17503_5_gram1071_run8 : Option (Grid 11) := box17503_5_gram1071_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1071_run8_eq : (box17503_5_gram1071_run0.bind (run row17503Orientation.signs 8 0x5042429692714251923164802150321091a85198a98591a451a495a354a3a9436052978193814381a371215053a891a851a850a886a791a451a450a454a3)) = box17503_5_gram1071_run8 := by decide +kernel

private def box17503_5_gram1071_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1071_run8.bind (run row17503Orientation.signs 8 0x5042429692714251923164802150321091a85198a98591a451a495a354a3a9436052978193814381a371215053a8))).map Grid.toRows)
private def box17503_5_gram1071_run16 : Option (Grid 11) := box17503_5_gram1071_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1071_run16_eq : (box17503_5_gram1071_run8.bind (run row17503Orientation.signs 8 0x5042429692714251923164802150321091a85198a98591a451a495a354a3a9436052978193814381a371215053a8)) = box17503_5_gram1071_run16 := by decide +kernel

private def box17503_5_gram1071_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1071_run16.bind (run row17503Orientation.signs 8 0x5042429692714251923164802150321091a85198a98591a451a495a354a3))).map Grid.toRows)
private def box17503_5_gram1071_run24 : Option (Grid 11) := box17503_5_gram1071_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1071_run24_eq : (box17503_5_gram1071_run16.bind (run row17503Orientation.signs 8 0x5042429692714251923164802150321091a85198a98591a451a495a354a3)) = box17503_5_gram1071_run24 := by decide +kernel

private def box17503_5_gram1071_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1071_run24.bind (run row17503Orientation.signs 7 0x5042429692714251923164802150))).map Grid.toRows)
private def box17503_5_gram1071_run32 : Option (Grid 11) := box17503_5_gram1071_run32Rows.map Grid.ofRows
private theorem box17503_5_gram1071_run32_eq : (box17503_5_gram1071_run24.bind (run row17503Orientation.signs 7 0x5042429692714251923164802150)) = box17503_5_gram1071_run32 := by decide +kernel

private theorem box17503_5_gram1071_run : box17503_5_gram1065_right.bind (run row17503Orientation.signs 39 0x5042429692714251923164802150321091a85198a98591a451a495a354a3a9436052978193814381a371215053a891a851a850a886a791a451a450a454a3718387a184a140a1a981a081a371a031) = box17503_5_gram1071_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x5042429692714251923164802150321091a85198a98591a451a495a354a3a9436052978193814381a371215053a891a851a850a886a791a451a450a454a3718387a184a140a1a981a081a371a031 box17503_5_gram1071_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x5042429692714251923164802150321091a85198a98591a451a495a354a3a9436052978193814381a371215053a891a851a850a886a791a451a450a454a3 box17503_5_gram1071_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x5042429692714251923164802150321091a85198a98591a451a495a354a3a9436052978193814381a371215053a8 box17503_5_gram1071_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x5042429692714251923164802150321091a85198a98591a451a495a354a3 box17503_5_gram1071_run24_eq (box17503_5_gram1071_run32_eq))))

def box17503_5_gram1071 : Tree 11 := .close 39 0x5042429692714251923164802150321091a85198a98591a451a495a354a3a9436052978193814381a371215053a891a851a850a886a791a451a450a454a3718387a184a140a1a981a081a371a031
private theorem box17503_5_gram1071_checked : box17503_5_gram1071.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1065_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1071_run (by decide +kernel)

def box17503_5_gram1065 : Tree 11 := .split 14 0x91a4a98153a891a454a14381a371a94191a851a851a4718387a18031 1 10 (184029020196662) box17503_5_gram1066 box17503_5_gram1071
private theorem box17503_5_gram1065_checked : box17503_5_gram1065.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1049_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1065_run box17503_5_gram1065_left_eq box17503_5_gram1065_right_eq box17503_5_gram1066_checked box17503_5_gram1071_checked

def box17503_5_gram1049 : Tree 11 := .split 0 0x0 1 8 (122614586246532) box17503_5_gram1050 box17503_5_gram1065
theorem box17503_5_gram1049_checked : box17503_5_gram1049.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1048_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1049_run box17503_5_gram1049_left_eq box17503_5_gram1049_right_eq box17503_5_gram1050_checked box17503_5_gram1065_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
