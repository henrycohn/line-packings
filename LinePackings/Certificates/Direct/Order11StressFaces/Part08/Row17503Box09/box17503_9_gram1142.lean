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
private def box17503_9_gram1142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1141_left.bind (run row17503Orientation.signs 3 0xa083a3818031))).map Grid.toRows)
private def box17503_9_gram1142_run0 : Option (Grid 11) := box17503_9_gram1142_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1142_run0_eq : (box17503_9_gram1141_left.bind (run row17503Orientation.signs 3 0xa083a3818031)) = box17503_9_gram1142_run0 := by decide +kernel

private theorem box17503_9_gram1142_run : box17503_9_gram1141_left.bind (run row17503Orientation.signs 3 0xa083a3818031) = box17503_9_gram1142_run0 :=
  box17503_9_gram1142_run0_eq

private def box17503_9_gram1142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1142_run0 0 0 1 10 (110497207829156) false).map Grid.toRows)
private def box17503_9_gram1142_left : Option (Grid 11) := box17503_9_gram1142_leftRows.map Grid.ofRows
private theorem box17503_9_gram1142_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1142_run0 0 0 1 10 (110497207829156) false = box17503_9_gram1142_left := by decide +kernel

private def box17503_9_gram1142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1142_run0 0 0 1 10 (110497207829156) true).map Grid.toRows)
private def box17503_9_gram1142_right : Option (Grid 11) := box17503_9_gram1142_rightRows.map Grid.ofRows
private theorem box17503_9_gram1142_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1142_run0 0 0 1 10 (110497207829156) true = box17503_9_gram1142_right := by decide +kernel

private def box17503_9_gram1143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1142_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a042a0a28540a1978182a0a087918387a19381745187a575a154a1a25151a8918484a1a081))).map Grid.toRows)
private def box17503_9_gram1143_run0 : Option (Grid 11) := box17503_9_gram1143_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1143_run0_eq : (box17503_9_gram1142_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a042a0a28540a1978182a0a087918387a19381745187a575a154a1a25151a8918484a1a081)) = box17503_9_gram1143_run0 := by decide +kernel

private def box17503_9_gram1143_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1143_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a042a0a28540a1978182a0a087918387a193817451))).map Grid.toRows)
private def box17503_9_gram1143_run8 : Option (Grid 11) := box17503_9_gram1143_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1143_run8_eq : (box17503_9_gram1143_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a042a0a28540a1978182a0a087918387a193817451)) = box17503_9_gram1143_run8 := by decide +kernel

private def box17503_9_gram1143_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1143_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a042a0a285))).map Grid.toRows)
private def box17503_9_gram1143_run16 : Option (Grid 11) := box17503_9_gram1143_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1143_run16_eq : (box17503_9_gram1143_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a042a0a285)) = box17503_9_gram1143_run16 := by decide +kernel

private theorem box17503_9_gram1143_run : box17503_9_gram1142_left.bind (run row17503Orientation.signs 24 0xa28582a0a28582a0a28582a042a0a28540a1978182a0a087918387a19381745187a575a154a1a25151a8918484a1a081) = box17503_9_gram1143_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa28582a0a28582a0a28582a042a0a28540a1978182a0a087918387a19381745187a575a154a1a25151a8918484a1a081 box17503_9_gram1143_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa28582a0a28582a0a28582a042a0a28540a1978182a0a087918387a193817451 box17503_9_gram1143_run8_eq (box17503_9_gram1143_run16_eq))

private def box17503_9_gram1143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1143_run16 0 0 8 10 (-60200535394216) false).map Grid.toRows)
private def box17503_9_gram1143_left : Option (Grid 11) := box17503_9_gram1143_leftRows.map Grid.ofRows
private theorem box17503_9_gram1143_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1143_run16 0 0 8 10 (-60200535394216) false = box17503_9_gram1143_left := by decide +kernel

private def box17503_9_gram1143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1143_run16 0 0 8 10 (-60200535394216) true).map Grid.toRows)
private def box17503_9_gram1143_right : Option (Grid 11) := box17503_9_gram1143_rightRows.map Grid.ofRows
private theorem box17503_9_gram1143_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1143_run16 0 0 8 10 (-60200535394216) true = box17503_9_gram1143_right := by decide +kernel

private def box17503_9_gram1144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1143_left.bind (run row17503Orientation.signs 8 0x9183934242a121a0324042989276a28592a172a142a1a981978182a021a0a285918484a1438184a082a0))).map Grid.toRows)
private def box17503_9_gram1144_run0 : Option (Grid 11) := box17503_9_gram1144_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1144_run0_eq : (box17503_9_gram1143_left.bind (run row17503Orientation.signs 8 0x9183934242a121a0324042989276a28592a172a142a1a981978182a021a0a285918484a1438184a082a0)) = box17503_9_gram1144_run0 := by decide +kernel

private def box17503_9_gram1144_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1144_run0.bind (run row17503Orientation.signs 8 0x9183934242a121a0324042989276a28592a172a142a1a9819781))).map Grid.toRows)
private def box17503_9_gram1144_run8 : Option (Grid 11) := box17503_9_gram1144_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1144_run8_eq : (box17503_9_gram1144_run0.bind (run row17503Orientation.signs 8 0x9183934242a121a0324042989276a28592a172a142a1a9819781)) = box17503_9_gram1144_run8 := by decide +kernel

private def box17503_9_gram1144_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1144_run8.bind (run row17503Orientation.signs 5 0x9183934242a121a03240))).map Grid.toRows)
private def box17503_9_gram1144_run16 : Option (Grid 11) := box17503_9_gram1144_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1144_run16_eq : (box17503_9_gram1144_run8.bind (run row17503Orientation.signs 5 0x9183934242a121a03240)) = box17503_9_gram1144_run16 := by decide +kernel

private theorem box17503_9_gram1144_run : box17503_9_gram1143_left.bind (run row17503Orientation.signs 21 0x9183934242a121a0324042989276a28592a172a142a1a981978182a021a0a285918484a1438184a082a0) = box17503_9_gram1144_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x9183934242a121a0324042989276a28592a172a142a1a981978182a021a0a285918484a1438184a082a0 box17503_9_gram1144_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x9183934242a121a0324042989276a28592a172a142a1a9819781 box17503_9_gram1144_run8_eq (box17503_9_gram1144_run16_eq))

def box17503_9_gram1144 : Tree 11 := .close 21 0x9183934242a121a0324042989276a28592a172a142a1a981978182a021a0a285918484a1438184a082a0
private theorem box17503_9_gram1144_checked : box17503_9_gram1144.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1143_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1144_run (by decide +kernel)

private def box17503_9_gram1145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1143_right.bind (run row17503Orientation.signs 8 0x927697a474a192a1a981a92121a0a0879276a2857285918487a184a1a08182a0))).map Grid.toRows)
private def box17503_9_gram1145_run0 : Option (Grid 11) := box17503_9_gram1145_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1145_run0_eq : (box17503_9_gram1143_right.bind (run row17503Orientation.signs 8 0x927697a474a192a1a981a92121a0a0879276a2857285918487a184a1a08182a0)) = box17503_9_gram1145_run0 := by decide +kernel

private def box17503_9_gram1145_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1145_run0.bind (run row17503Orientation.signs 8 0x927697a474a192a1a981a92121a0a087))).map Grid.toRows)
private def box17503_9_gram1145_run8 : Option (Grid 11) := box17503_9_gram1145_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1145_run8_eq : (box17503_9_gram1145_run0.bind (run row17503Orientation.signs 8 0x927697a474a192a1a981a92121a0a087)) = box17503_9_gram1145_run8 := by decide +kernel

private theorem box17503_9_gram1145_run : box17503_9_gram1143_right.bind (run row17503Orientation.signs 16 0x927697a474a192a1a981a92121a0a0879276a2857285918487a184a1a08182a0) = box17503_9_gram1145_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x927697a474a192a1a981a92121a0a0879276a2857285918487a184a1a08182a0 box17503_9_gram1145_run0_eq (box17503_9_gram1145_run8_eq)

def box17503_9_gram1145 : Tree 11 := .close 16 0x927697a474a192a1a981a92121a0a0879276a2857285918487a184a1a08182a0
private theorem box17503_9_gram1145_checked : box17503_9_gram1145.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1143_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1145_run (by decide +kernel)

def box17503_9_gram1143 : Tree 11 := .split 24 0xa28582a0a28582a0a28582a042a0a28540a1978182a0a087918387a19381745187a575a154a1a25151a8918484a1a081 8 10 (-60200535394216) box17503_9_gram1144 box17503_9_gram1145
private theorem box17503_9_gram1143_checked : box17503_9_gram1143.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1142_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1143_run box17503_9_gram1143_left_eq box17503_9_gram1143_right_eq box17503_9_gram1144_checked box17503_9_gram1145_checked

private theorem box17503_9_gram1146_run : box17503_9_gram1142_right.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram1142_right :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram1142_right

private def box17503_9_gram1146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1142_right 0 0 8 10 (-60200535394216) false).map Grid.toRows)
private def box17503_9_gram1146_left : Option (Grid 11) := box17503_9_gram1146_leftRows.map Grid.ofRows
private theorem box17503_9_gram1146_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1142_right 0 0 8 10 (-60200535394216) false = box17503_9_gram1146_left := by decide +kernel

private def box17503_9_gram1146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1142_right 0 0 8 10 (-60200535394216) true).map Grid.toRows)
private def box17503_9_gram1146_right : Option (Grid 11) := box17503_9_gram1146_rightRows.map Grid.ofRows
private theorem box17503_9_gram1146_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1142_right 0 0 8 10 (-60200535394216) true = box17503_9_gram1146_right := by decide +kernel

private def box17503_9_gram1147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1146_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285904182a087a575a14081a25151a884a1a081))).map Grid.toRows)
private def box17503_9_gram1147_run0 : Option (Grid 11) := box17503_9_gram1147_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1147_run0_eq : (box17503_9_gram1146_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285904182a087a575a14081a25151a884a1a081)) = box17503_9_gram1147_run0 := by decide +kernel

private def box17503_9_gram1147_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1147_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a2859041))).map Grid.toRows)
private def box17503_9_gram1147_run8 : Option (Grid 11) := box17503_9_gram1147_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1147_run8_eq : (box17503_9_gram1147_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a2859041)) = box17503_9_gram1147_run8 := by decide +kernel

private def box17503_9_gram1147_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1147_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_9_gram1147_run16 : Option (Grid 11) := box17503_9_gram1147_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1147_run16_eq : (box17503_9_gram1147_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0)) = box17503_9_gram1147_run16 := by decide +kernel

private def box17503_9_gram1147_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1147_run16.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0))).map Grid.toRows)
private def box17503_9_gram1147_run24 : Option (Grid 11) := box17503_9_gram1147_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1147_run24_eq : (box17503_9_gram1147_run16.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0)) = box17503_9_gram1147_run24 := by decide +kernel

private theorem box17503_9_gram1147_run : box17503_9_gram1146_left.bind (run row17503Orientation.signs 28 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285904182a087a575a14081a25151a884a1a081) = box17503_9_gram1147_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285904182a087a575a14081a25151a884a1a081 box17503_9_gram1147_run0_eq (run_from_eq row17503Orientation.signs 8 12 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a2859041 box17503_9_gram1147_run8_eq (run_from_eq row17503Orientation.signs 8 4 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0 box17503_9_gram1147_run16_eq (box17503_9_gram1147_run24_eq)))

private def box17503_9_gram1147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1147_run24 0 0 1 8 (161932018082701) false).map Grid.toRows)
private def box17503_9_gram1147_left : Option (Grid 11) := box17503_9_gram1147_leftRows.map Grid.ofRows
private theorem box17503_9_gram1147_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1147_run24 0 0 1 8 (161932018082701) false = box17503_9_gram1147_left := by decide +kernel

private def box17503_9_gram1147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1147_run24 0 0 1 8 (161932018082701) true).map Grid.toRows)
private def box17503_9_gram1147_right : Option (Grid 11) := box17503_9_gram1147_rightRows.map Grid.ofRows
private theorem box17503_9_gram1147_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1147_run24 0 0 1 8 (161932018082701) true = box17503_9_gram1147_right := by decide +kernel

private def box17503_9_gram1148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1147_left.bind (run row17503Orientation.signs 8 0x92769285954354a1978193814381725184a082a021a053a851a8a2859184918387a184a140a1a3819381a081803182a0))).map Grid.toRows)
private def box17503_9_gram1148_run0 : Option (Grid 11) := box17503_9_gram1148_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1148_run0_eq : (box17503_9_gram1147_left.bind (run row17503Orientation.signs 8 0x92769285954354a1978193814381725184a082a021a053a851a8a2859184918387a184a140a1a3819381a081803182a0)) = box17503_9_gram1148_run0 := by decide +kernel

private def box17503_9_gram1148_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1148_run0.bind (run row17503Orientation.signs 8 0x92769285954354a1978193814381725184a082a021a053a851a8a28591849183))).map Grid.toRows)
private def box17503_9_gram1148_run8 : Option (Grid 11) := box17503_9_gram1148_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1148_run8_eq : (box17503_9_gram1148_run0.bind (run row17503Orientation.signs 8 0x92769285954354a1978193814381725184a082a021a053a851a8a28591849183)) = box17503_9_gram1148_run8 := by decide +kernel

private def box17503_9_gram1148_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1148_run8.bind (run row17503Orientation.signs 8 0x92769285954354a19781938143817251))).map Grid.toRows)
private def box17503_9_gram1148_run16 : Option (Grid 11) := box17503_9_gram1148_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1148_run16_eq : (box17503_9_gram1148_run8.bind (run row17503Orientation.signs 8 0x92769285954354a19781938143817251)) = box17503_9_gram1148_run16 := by decide +kernel

private theorem box17503_9_gram1148_run : box17503_9_gram1147_left.bind (run row17503Orientation.signs 24 0x92769285954354a1978193814381725184a082a021a053a851a8a2859184918387a184a140a1a3819381a081803182a0) = box17503_9_gram1148_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x92769285954354a1978193814381725184a082a021a053a851a8a2859184918387a184a140a1a3819381a081803182a0 box17503_9_gram1148_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x92769285954354a1978193814381725184a082a021a053a851a8a28591849183 box17503_9_gram1148_run8_eq (box17503_9_gram1148_run16_eq))

def box17503_9_gram1148 : Tree 11 := .close 24 0x92769285954354a1978193814381725184a082a021a053a851a8a2859184918387a184a140a1a3819381a081803182a0
private theorem box17503_9_gram1148_checked : box17503_9_gram1148.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1147_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1148_run (by decide +kernel)

private def box17503_9_gram1149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1147_right.bind (run row17503Orientation.signs 8 0x409890529285954354a193814381408182a053a851a850a8a2859184918384a1a3819381a081803182a0))).map Grid.toRows)
private def box17503_9_gram1149_run0 : Option (Grid 11) := box17503_9_gram1149_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1149_run0_eq : (box17503_9_gram1147_right.bind (run row17503Orientation.signs 8 0x409890529285954354a193814381408182a053a851a850a8a2859184918384a1a3819381a081803182a0)) = box17503_9_gram1149_run0 := by decide +kernel

private def box17503_9_gram1149_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1149_run0.bind (run row17503Orientation.signs 8 0x409890529285954354a193814381408182a053a851a850a8a285))).map Grid.toRows)
private def box17503_9_gram1149_run8 : Option (Grid 11) := box17503_9_gram1149_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1149_run8_eq : (box17503_9_gram1149_run0.bind (run row17503Orientation.signs 8 0x409890529285954354a193814381408182a053a851a850a8a285)) = box17503_9_gram1149_run8 := by decide +kernel

private def box17503_9_gram1149_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1149_run8.bind (run row17503Orientation.signs 5 0x409890529285954354a1))).map Grid.toRows)
private def box17503_9_gram1149_run16 : Option (Grid 11) := box17503_9_gram1149_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1149_run16_eq : (box17503_9_gram1149_run8.bind (run row17503Orientation.signs 5 0x409890529285954354a1)) = box17503_9_gram1149_run16 := by decide +kernel

private theorem box17503_9_gram1149_run : box17503_9_gram1147_right.bind (run row17503Orientation.signs 21 0x409890529285954354a193814381408182a053a851a850a8a2859184918384a1a3819381a081803182a0) = box17503_9_gram1149_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x409890529285954354a193814381408182a053a851a850a8a2859184918384a1a3819381a081803182a0 box17503_9_gram1149_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x409890529285954354a193814381408182a053a851a850a8a285 box17503_9_gram1149_run8_eq (box17503_9_gram1149_run16_eq))

def box17503_9_gram1149 : Tree 11 := .close 21 0x409890529285954354a193814381408182a053a851a850a8a2859184918384a1a3819381a081803182a0
private theorem box17503_9_gram1149_checked : box17503_9_gram1149.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1147_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1149_run (by decide +kernel)

def box17503_9_gram1147 : Tree 11 := .split 28 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285904182a087a575a14081a25151a884a1a081 1 8 (161932018082701) box17503_9_gram1148 box17503_9_gram1149
private theorem box17503_9_gram1147_checked : box17503_9_gram1147.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1146_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1147_run box17503_9_gram1147_left_eq box17503_9_gram1147_right_eq box17503_9_gram1148_checked box17503_9_gram1149_checked

private def box17503_9_gram1150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1146_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a075a8a087918387a19381425187a5918375a154a1a25153a851a8918484a1a381a081))).map Grid.toRows)
private def box17503_9_gram1150_run0 : Option (Grid 11) := box17503_9_gram1150_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1150_run0_eq : (box17503_9_gram1146_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a075a8a087918387a19381425187a5918375a154a1a25153a851a8918484a1a381a081)) = box17503_9_gram1150_run0 := by decide +kernel

private def box17503_9_gram1150_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1150_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a075a8a087918387a19381425187a5918375a1))).map Grid.toRows)
private def box17503_9_gram1150_run8 : Option (Grid 11) := box17503_9_gram1150_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1150_run8_eq : (box17503_9_gram1150_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a075a8a087918387a19381425187a5918375a1)) = box17503_9_gram1150_run8 := by decide +kernel

private def box17503_9_gram1150_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1150_run8.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a28582a075a8))).map Grid.toRows)
private def box17503_9_gram1150_run16 : Option (Grid 11) := box17503_9_gram1150_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1150_run16_eq : (box17503_9_gram1150_run8.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a28582a075a8)) = box17503_9_gram1150_run16 := by decide +kernel

private theorem box17503_9_gram1150_run : box17503_9_gram1146_right.bind (run row17503Orientation.signs 23 0xa28582a0a28582a0a28582a075a8a087918387a19381425187a5918375a154a1a25153a851a8918484a1a381a081) = box17503_9_gram1150_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa28582a0a28582a0a28582a075a8a087918387a19381425187a5918375a154a1a25153a851a8918484a1a381a081 box17503_9_gram1150_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa28582a0a28582a0a28582a075a8a087918387a19381425187a5918375a1 box17503_9_gram1150_run8_eq (box17503_9_gram1150_run16_eq))

private def box17503_9_gram1150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1150_run16 0 0 1 8 (161932018082701) false).map Grid.toRows)
private def box17503_9_gram1150_left : Option (Grid 11) := box17503_9_gram1150_leftRows.map Grid.ofRows
private theorem box17503_9_gram1150_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1150_run16 0 0 1 8 (161932018082701) false = box17503_9_gram1150_left := by decide +kernel

private def box17503_9_gram1150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1150_run16 0 0 1 8 (161932018082701) true).map Grid.toRows)
private def box17503_9_gram1150_right : Option (Grid 11) := box17503_9_gram1150_rightRows.map Grid.ofRows
private theorem box17503_9_gram1150_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1150_run16 0 0 1 8 (161932018082701) true = box17503_9_gram1150_right := by decide +kernel

private def box17503_9_gram1151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1150_left.bind (run row17503Orientation.signs 8 0x934242a19381438184a021a032404298a0879276a2859285728591849183954387a184a142a140a1978193814381a081803182a0))).map Grid.toRows)
private def box17503_9_gram1151_run0 : Option (Grid 11) := box17503_9_gram1151_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1151_run0_eq : (box17503_9_gram1150_left.bind (run row17503Orientation.signs 8 0x934242a19381438184a021a032404298a0879276a2859285728591849183954387a184a142a140a1978193814381a081803182a0)) = box17503_9_gram1151_run0 := by decide +kernel

private def box17503_9_gram1151_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1151_run0.bind (run row17503Orientation.signs 8 0x934242a19381438184a021a032404298a0879276a2859285728591849183954387a184a1))).map Grid.toRows)
private def box17503_9_gram1151_run8 : Option (Grid 11) := box17503_9_gram1151_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1151_run8_eq : (box17503_9_gram1151_run0.bind (run row17503Orientation.signs 8 0x934242a19381438184a021a032404298a0879276a2859285728591849183954387a184a1)) = box17503_9_gram1151_run8 := by decide +kernel

private def box17503_9_gram1151_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1151_run8.bind (run row17503Orientation.signs 8 0x934242a19381438184a021a032404298a0879276))).map Grid.toRows)
private def box17503_9_gram1151_run16 : Option (Grid 11) := box17503_9_gram1151_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1151_run16_eq : (box17503_9_gram1151_run8.bind (run row17503Orientation.signs 8 0x934242a19381438184a021a032404298a0879276)) = box17503_9_gram1151_run16 := by decide +kernel

private def box17503_9_gram1151_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1151_run16.bind (run row17503Orientation.signs 2 0x934242a1))).map Grid.toRows)
private def box17503_9_gram1151_run24 : Option (Grid 11) := box17503_9_gram1151_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1151_run24_eq : (box17503_9_gram1151_run16.bind (run row17503Orientation.signs 2 0x934242a1)) = box17503_9_gram1151_run24 := by decide +kernel

private theorem box17503_9_gram1151_run : box17503_9_gram1150_left.bind (run row17503Orientation.signs 26 0x934242a19381438184a021a032404298a0879276a2859285728591849183954387a184a142a140a1978193814381a081803182a0) = box17503_9_gram1151_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x934242a19381438184a021a032404298a0879276a2859285728591849183954387a184a142a140a1978193814381a081803182a0 box17503_9_gram1151_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x934242a19381438184a021a032404298a0879276a2859285728591849183954387a184a1 box17503_9_gram1151_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x934242a19381438184a021a032404298a0879276 box17503_9_gram1151_run16_eq (box17503_9_gram1151_run24_eq)))

def box17503_9_gram1151 : Tree 11 := .close 26 0x934242a19381438184a021a032404298a0879276a2859285728591849183954387a184a142a140a1978193814381a081803182a0
private theorem box17503_9_gram1151_checked : box17503_9_gram1151.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1150_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1151_run (by decide +kernel)

private def box17503_9_gram1152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1150_right.bind (run row17503Orientation.signs 8 0x21a772969276a2859285954354a1978193814381725182a021a053a851a89184918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_9_gram1152_run0 : Option (Grid 11) := box17503_9_gram1152_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1152_run0_eq : (box17503_9_gram1150_right.bind (run row17503Orientation.signs 8 0x21a772969276a2859285954354a1978193814381725182a021a053a851a89184918384a1a3819381a0818031)) = box17503_9_gram1152_run0 := by decide +kernel

private def box17503_9_gram1152_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1152_run0.bind (run row17503Orientation.signs 8 0x21a772969276a2859285954354a1978193814381725182a021a053a8))).map Grid.toRows)
private def box17503_9_gram1152_run8 : Option (Grid 11) := box17503_9_gram1152_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1152_run8_eq : (box17503_9_gram1152_run0.bind (run row17503Orientation.signs 8 0x21a772969276a2859285954354a1978193814381725182a021a053a8)) = box17503_9_gram1152_run8 := by decide +kernel

private def box17503_9_gram1152_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1152_run8.bind (run row17503Orientation.signs 6 0x21a772969276a28592859543))).map Grid.toRows)
private def box17503_9_gram1152_run16 : Option (Grid 11) := box17503_9_gram1152_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1152_run16_eq : (box17503_9_gram1152_run8.bind (run row17503Orientation.signs 6 0x21a772969276a28592859543)) = box17503_9_gram1152_run16 := by decide +kernel

private theorem box17503_9_gram1152_run : box17503_9_gram1150_right.bind (run row17503Orientation.signs 22 0x21a772969276a2859285954354a1978193814381725182a021a053a851a89184918384a1a3819381a0818031) = box17503_9_gram1152_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x21a772969276a2859285954354a1978193814381725182a021a053a851a89184918384a1a3819381a0818031 box17503_9_gram1152_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x21a772969276a2859285954354a1978193814381725182a021a053a8 box17503_9_gram1152_run8_eq (box17503_9_gram1152_run16_eq))

def box17503_9_gram1152 : Tree 11 := .close 22 0x21a772969276a2859285954354a1978193814381725182a021a053a851a89184918384a1a3819381a0818031
private theorem box17503_9_gram1152_checked : box17503_9_gram1152.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1150_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1152_run (by decide +kernel)

def box17503_9_gram1150 : Tree 11 := .split 23 0xa28582a0a28582a0a28582a075a8a087918387a19381425187a5918375a154a1a25153a851a8918484a1a381a081 1 8 (161932018082701) box17503_9_gram1151 box17503_9_gram1152
private theorem box17503_9_gram1150_checked : box17503_9_gram1150.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1146_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1150_run box17503_9_gram1150_left_eq box17503_9_gram1150_right_eq box17503_9_gram1151_checked box17503_9_gram1152_checked

def box17503_9_gram1146 : Tree 11 := .split 0 0x0 8 10 (-60200535394216) box17503_9_gram1147 box17503_9_gram1150
private theorem box17503_9_gram1146_checked : box17503_9_gram1146.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1142_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1146_run box17503_9_gram1146_left_eq box17503_9_gram1146_right_eq box17503_9_gram1147_checked box17503_9_gram1150_checked

def box17503_9_gram1142 : Tree 11 := .split 3 0xa083a3818031 1 10 (110497207829156) box17503_9_gram1143 box17503_9_gram1146
theorem box17503_9_gram1142_checked : box17503_9_gram1142.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1141_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1142_run box17503_9_gram1142_left_eq box17503_9_gram1142_right_eq box17503_9_gram1143_checked box17503_9_gram1146_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
