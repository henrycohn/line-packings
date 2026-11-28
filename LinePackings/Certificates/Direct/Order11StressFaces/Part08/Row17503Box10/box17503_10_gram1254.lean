module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

/-! # Gram checks for row 17503 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_10_gram1254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1253_left.bind (run row17503Orientation.signs 3 0xa083a3818031))).map Grid.toRows)
private def box17503_10_gram1254_run0 : Option (Grid 11) := box17503_10_gram1254_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1254_run0_eq : (box17503_10_gram1253_left.bind (run row17503Orientation.signs 3 0xa083a3818031)) = box17503_10_gram1254_run0 := by decide +kernel

private theorem box17503_10_gram1254_run : box17503_10_gram1253_left.bind (run row17503Orientation.signs 3 0xa083a3818031) = box17503_10_gram1254_run0 :=
  box17503_10_gram1254_run0_eq

private def box17503_10_gram1254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1254_run0 0 0 1 10 (111268983051703) false).map Grid.toRows)
private def box17503_10_gram1254_left : Option (Grid 11) := box17503_10_gram1254_leftRows.map Grid.ofRows
private theorem box17503_10_gram1254_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1254_run0 0 0 1 10 (111268983051703) false = box17503_10_gram1254_left := by decide +kernel

private def box17503_10_gram1254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1254_run0 0 0 1 10 (111268983051703) true).map Grid.toRows)
private def box17503_10_gram1254_right : Option (Grid 11) := box17503_10_gram1254_rightRows.map Grid.ofRows
private theorem box17503_10_gram1254_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1254_run0 0 0 1 10 (111268983051703) true = box17503_10_gram1254_right := by decide +kernel

private def box17503_10_gram1255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1254_left.bind (run row17503Orientation.signs 7 0xa08787a187a575a1a25151a8a081))).map Grid.toRows)
private def box17503_10_gram1255_run0 : Option (Grid 11) := box17503_10_gram1255_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1255_run0_eq : (box17503_10_gram1254_left.bind (run row17503Orientation.signs 7 0xa08787a187a575a1a25151a8a081)) = box17503_10_gram1255_run0 := by decide +kernel

private theorem box17503_10_gram1255_run : box17503_10_gram1254_left.bind (run row17503Orientation.signs 7 0xa08787a187a575a1a25151a8a081) = box17503_10_gram1255_run0 :=
  box17503_10_gram1255_run0_eq

private def box17503_10_gram1255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1255_run0 0 0 8 10 (-61167687849078) false).map Grid.toRows)
private def box17503_10_gram1255_left : Option (Grid 11) := box17503_10_gram1255_leftRows.map Grid.ofRows
private theorem box17503_10_gram1255_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1255_run0 0 0 8 10 (-61167687849078) false = box17503_10_gram1255_left := by decide +kernel

private def box17503_10_gram1255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1255_run0 0 0 8 10 (-61167687849078) true).map Grid.toRows)
private def box17503_10_gram1255_right : Option (Grid 11) := box17503_10_gram1255_rightRows.map Grid.ofRows
private theorem box17503_10_gram1255_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1255_run0 0 0 8 10 (-61167687849078) true = box17503_10_gram1255_right := by decide +kernel

private def box17503_10_gram1256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1255_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a091839381a25151a8918484a1))).map Grid.toRows)
private def box17503_10_gram1256_run0 : Option (Grid 11) := box17503_10_gram1256_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1256_run0_eq : (box17503_10_gram1255_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a091839381a25151a8918484a1)) = box17503_10_gram1256_run0 := by decide +kernel

private def box17503_10_gram1256_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1256_run0.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0))).map Grid.toRows)
private def box17503_10_gram1256_run8 : Option (Grid 11) := box17503_10_gram1256_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1256_run8_eq : (box17503_10_gram1256_run0.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0)) = box17503_10_gram1256_run8 := by decide +kernel

private theorem box17503_10_gram1256_run : box17503_10_gram1255_left.bind (run row17503Orientation.signs 12 0xa28582a0a28582a0a28582a091839381a25151a8918484a1) = box17503_10_gram1256_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa28582a0a28582a0a28582a091839381a25151a8918484a1 box17503_10_gram1256_run0_eq (box17503_10_gram1256_run8_eq)

private def box17503_10_gram1256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1256_run8 0 0 1 8 (162490318342379) false).map Grid.toRows)
private def box17503_10_gram1256_left : Option (Grid 11) := box17503_10_gram1256_leftRows.map Grid.ofRows
private theorem box17503_10_gram1256_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1256_run8 0 0 1 8 (162490318342379) false = box17503_10_gram1256_left := by decide +kernel

private def box17503_10_gram1256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1256_run8 0 0 1 8 (162490318342379) true).map Grid.toRows)
private def box17503_10_gram1256_right : Option (Grid 11) := box17503_10_gram1256_rightRows.map Grid.ofRows
private theorem box17503_10_gram1256_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1256_run8 0 0 1 8 (162490318342379) true = box17503_10_gram1256_right := by decide +kernel

private def box17503_10_gram1257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1256_left.bind (run row17503Orientation.signs 8 0x932121a0321021a9a0879276a285918487a184a172a1a98197819381a081803182a021a0))).map Grid.toRows)
private def box17503_10_gram1257_run0 : Option (Grid 11) := box17503_10_gram1257_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1257_run0_eq : (box17503_10_gram1256_left.bind (run row17503Orientation.signs 8 0x932121a0321021a9a0879276a285918487a184a172a1a98197819381a081803182a021a0)) = box17503_10_gram1257_run0 := by decide +kernel

private def box17503_10_gram1257_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1257_run0.bind (run row17503Orientation.signs 8 0x932121a0321021a9a0879276a285918487a184a1))).map Grid.toRows)
private def box17503_10_gram1257_run8 : Option (Grid 11) := box17503_10_gram1257_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1257_run8_eq : (box17503_10_gram1257_run0.bind (run row17503Orientation.signs 8 0x932121a0321021a9a0879276a285918487a184a1)) = box17503_10_gram1257_run8 := by decide +kernel

private def box17503_10_gram1257_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1257_run8.bind (run row17503Orientation.signs 2 0x932121a0))).map Grid.toRows)
private def box17503_10_gram1257_run16 : Option (Grid 11) := box17503_10_gram1257_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1257_run16_eq : (box17503_10_gram1257_run8.bind (run row17503Orientation.signs 2 0x932121a0)) = box17503_10_gram1257_run16 := by decide +kernel

private theorem box17503_10_gram1257_run : box17503_10_gram1256_left.bind (run row17503Orientation.signs 18 0x932121a0321021a9a0879276a285918487a184a172a1a98197819381a081803182a021a0) = box17503_10_gram1257_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x932121a0321021a9a0879276a285918487a184a172a1a98197819381a081803182a021a0 box17503_10_gram1257_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x932121a0321021a9a0879276a285918487a184a1 box17503_10_gram1257_run8_eq (box17503_10_gram1257_run16_eq))

def box17503_10_gram1257 : Tree 11 := .close 18 0x932121a0321021a9a0879276a285918487a184a172a1a98197819381a081803182a021a0
private theorem box17503_10_gram1257_checked : box17503_10_gram1257.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1256_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1257_run (by decide +kernel)

private def box17503_10_gram1258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1256_right.bind (run row17503Orientation.signs 8 0x92769285954354a1978193814381725182a021a053a851a89184918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_10_gram1258_run0 : Option (Grid 11) := box17503_10_gram1258_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1258_run0_eq : (box17503_10_gram1256_right.bind (run row17503Orientation.signs 8 0x92769285954354a1978193814381725182a021a053a851a89184918384a1a3819381a0818031)) = box17503_10_gram1258_run0 := by decide +kernel

private def box17503_10_gram1258_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1258_run0.bind (run row17503Orientation.signs 8 0x92769285954354a1978193814381725182a021a053a8))).map Grid.toRows)
private def box17503_10_gram1258_run8 : Option (Grid 11) := box17503_10_gram1258_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1258_run8_eq : (box17503_10_gram1258_run0.bind (run row17503Orientation.signs 8 0x92769285954354a1978193814381725182a021a053a8)) = box17503_10_gram1258_run8 := by decide +kernel

private def box17503_10_gram1258_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1258_run8.bind (run row17503Orientation.signs 3 0x927692859543))).map Grid.toRows)
private def box17503_10_gram1258_run16 : Option (Grid 11) := box17503_10_gram1258_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1258_run16_eq : (box17503_10_gram1258_run8.bind (run row17503Orientation.signs 3 0x927692859543)) = box17503_10_gram1258_run16 := by decide +kernel

private theorem box17503_10_gram1258_run : box17503_10_gram1256_right.bind (run row17503Orientation.signs 19 0x92769285954354a1978193814381725182a021a053a851a89184918384a1a3819381a0818031) = box17503_10_gram1258_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x92769285954354a1978193814381725182a021a053a851a89184918384a1a3819381a0818031 box17503_10_gram1258_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x92769285954354a1978193814381725182a021a053a8 box17503_10_gram1258_run8_eq (box17503_10_gram1258_run16_eq))

def box17503_10_gram1258 : Tree 11 := .close 19 0x92769285954354a1978193814381725182a021a053a851a89184918384a1a3819381a0818031
private theorem box17503_10_gram1258_checked : box17503_10_gram1258.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1256_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1258_run (by decide +kernel)

def box17503_10_gram1256 : Tree 11 := .split 12 0xa28582a0a28582a0a28582a091839381a25151a8918484a1 1 8 (162490318342379) box17503_10_gram1257 box17503_10_gram1258
private theorem box17503_10_gram1256_checked : box17503_10_gram1256.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1255_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1256_run box17503_10_gram1256_left_eq box17503_10_gram1256_right_eq box17503_10_gram1257_checked box17503_10_gram1258_checked

private def box17503_10_gram1259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1255_right.bind (run row17503Orientation.signs 8 0x905295a192a1a92121a0958021a99276a2857285978182a0a28591849084918375a140a1a9819381904184a082a075a871a851a850a8a087a2859184708387a184a140a1a08182a0))).map Grid.toRows)
private def box17503_10_gram1259_run0 : Option (Grid 11) := box17503_10_gram1259_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1259_run0_eq : (box17503_10_gram1255_right.bind (run row17503Orientation.signs 8 0x905295a192a1a92121a0958021a99276a2857285978182a0a28591849084918375a140a1a9819381904184a082a075a871a851a850a8a087a2859184708387a184a140a1a08182a0)) = box17503_10_gram1259_run0 := by decide +kernel

private def box17503_10_gram1259_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1259_run0.bind (run row17503Orientation.signs 8 0x905295a192a1a92121a0958021a99276a2857285978182a0a28591849084918375a140a1a9819381904184a082a075a871a851a850a8a087))).map Grid.toRows)
private def box17503_10_gram1259_run8 : Option (Grid 11) := box17503_10_gram1259_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1259_run8_eq : (box17503_10_gram1259_run0.bind (run row17503Orientation.signs 8 0x905295a192a1a92121a0958021a99276a2857285978182a0a28591849084918375a140a1a9819381904184a082a075a871a851a850a8a087)) = box17503_10_gram1259_run8 := by decide +kernel

private def box17503_10_gram1259_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1259_run8.bind (run row17503Orientation.signs 8 0x905295a192a1a92121a0958021a99276a2857285978182a0a28591849084918375a140a1a9819381))).map Grid.toRows)
private def box17503_10_gram1259_run16 : Option (Grid 11) := box17503_10_gram1259_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1259_run16_eq : (box17503_10_gram1259_run8.bind (run row17503Orientation.signs 8 0x905295a192a1a92121a0958021a99276a2857285978182a0a28591849084918375a140a1a9819381)) = box17503_10_gram1259_run16 := by decide +kernel

private def box17503_10_gram1259_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1259_run16.bind (run row17503Orientation.signs 8 0x905295a192a1a92121a0958021a99276a2857285978182a0))).map Grid.toRows)
private def box17503_10_gram1259_run24 : Option (Grid 11) := box17503_10_gram1259_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1259_run24_eq : (box17503_10_gram1259_run16.bind (run row17503Orientation.signs 8 0x905295a192a1a92121a0958021a99276a2857285978182a0)) = box17503_10_gram1259_run24 := by decide +kernel

private def box17503_10_gram1259_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1259_run24.bind (run row17503Orientation.signs 4 0x905295a192a1a921))).map Grid.toRows)
private def box17503_10_gram1259_run32 : Option (Grid 11) := box17503_10_gram1259_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1259_run32_eq : (box17503_10_gram1259_run24.bind (run row17503Orientation.signs 4 0x905295a192a1a921)) = box17503_10_gram1259_run32 := by decide +kernel

private theorem box17503_10_gram1259_run : box17503_10_gram1255_right.bind (run row17503Orientation.signs 36 0x905295a192a1a92121a0958021a99276a2857285978182a0a28591849084918375a140a1a9819381904184a082a075a871a851a850a8a087a2859184708387a184a140a1a08182a0) = box17503_10_gram1259_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x905295a192a1a92121a0958021a99276a2857285978182a0a28591849084918375a140a1a9819381904184a082a075a871a851a850a8a087a2859184708387a184a140a1a08182a0 box17503_10_gram1259_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x905295a192a1a92121a0958021a99276a2857285978182a0a28591849084918375a140a1a9819381904184a082a075a871a851a850a8a087 box17503_10_gram1259_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x905295a192a1a92121a0958021a99276a2857285978182a0a28591849084918375a140a1a9819381 box17503_10_gram1259_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x905295a192a1a92121a0958021a99276a2857285978182a0 box17503_10_gram1259_run24_eq (box17503_10_gram1259_run32_eq))))

def box17503_10_gram1259 : Tree 11 := .close 36 0x905295a192a1a92121a0958021a99276a2857285978182a0a28591849084918375a140a1a9819381904184a082a075a871a851a850a8a087a2859184708387a184a140a1a08182a0
private theorem box17503_10_gram1259_checked : box17503_10_gram1259.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1255_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1259_run (by decide +kernel)

def box17503_10_gram1255 : Tree 11 := .split 7 0xa08787a187a575a1a25151a8a081 8 10 (-61167687849078) box17503_10_gram1256 box17503_10_gram1259
private theorem box17503_10_gram1255_checked : box17503_10_gram1255.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1254_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1255_run box17503_10_gram1255_left_eq box17503_10_gram1255_right_eq box17503_10_gram1256_checked box17503_10_gram1259_checked

private theorem box17503_10_gram1260_run : box17503_10_gram1254_right.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram1254_right :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram1254_right

private def box17503_10_gram1260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1254_right 0 0 8 10 (-61167687849078) false).map Grid.toRows)
private def box17503_10_gram1260_left : Option (Grid 11) := box17503_10_gram1260_leftRows.map Grid.ofRows
private theorem box17503_10_gram1260_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1254_right 0 0 8 10 (-61167687849078) false = box17503_10_gram1260_left := by decide +kernel

private def box17503_10_gram1260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1254_right 0 0 8 10 (-61167687849078) true).map Grid.toRows)
private def box17503_10_gram1260_right : Option (Grid 11) := box17503_10_gram1260_rightRows.map Grid.ofRows
private theorem box17503_10_gram1260_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1254_right 0 0 8 10 (-61167687849078) true = box17503_10_gram1260_right := by decide +kernel

private def box17503_10_gram1261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1260_left.bind (run row17503Orientation.signs 4 0x87a575a1a25151a8))).map Grid.toRows)
private def box17503_10_gram1261_run0 : Option (Grid 11) := box17503_10_gram1261_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1261_run0_eq : (box17503_10_gram1260_left.bind (run row17503Orientation.signs 4 0x87a575a1a25151a8)) = box17503_10_gram1261_run0 := by decide +kernel

private theorem box17503_10_gram1261_run : box17503_10_gram1260_left.bind (run row17503Orientation.signs 4 0x87a575a1a25151a8) = box17503_10_gram1261_run0 :=
  box17503_10_gram1261_run0_eq

private def box17503_10_gram1261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1261_run0 0 0 1 8 (162490318342379) false).map Grid.toRows)
private def box17503_10_gram1261_left : Option (Grid 11) := box17503_10_gram1261_leftRows.map Grid.ofRows
private theorem box17503_10_gram1261_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1261_run0 0 0 1 8 (162490318342379) false = box17503_10_gram1261_left := by decide +kernel

private def box17503_10_gram1261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1261_run0 0 0 1 8 (162490318342379) true).map Grid.toRows)
private def box17503_10_gram1261_right : Option (Grid 11) := box17503_10_gram1261_rightRows.map Grid.ofRows
private theorem box17503_10_gram1261_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1261_run0 0 0 1 8 (162490318342379) true = box17503_10_gram1261_right := by decide +kernel

private def box17503_10_gram1262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1261_left.bind (run row17503Orientation.signs 8 0x8094905292769285954354a197819381438140817251903182a0215053a851a850a89184918387a184a1a3819381a0818031))).map Grid.toRows)
private def box17503_10_gram1262_run0 : Option (Grid 11) := box17503_10_gram1262_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1262_run0_eq : (box17503_10_gram1261_left.bind (run row17503Orientation.signs 8 0x8094905292769285954354a197819381438140817251903182a0215053a851a850a89184918387a184a1a3819381a0818031)) = box17503_10_gram1262_run0 := by decide +kernel

private def box17503_10_gram1262_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1262_run0.bind (run row17503Orientation.signs 8 0x8094905292769285954354a197819381438140817251903182a0215053a851a850a8))).map Grid.toRows)
private def box17503_10_gram1262_run8 : Option (Grid 11) := box17503_10_gram1262_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1262_run8_eq : (box17503_10_gram1262_run0.bind (run row17503Orientation.signs 8 0x8094905292769285954354a197819381438140817251903182a0215053a851a850a8)) = box17503_10_gram1262_run8 := by decide +kernel

private def box17503_10_gram1262_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1262_run8.bind (run row17503Orientation.signs 8 0x8094905292769285954354a1978193814381))).map Grid.toRows)
private def box17503_10_gram1262_run16 : Option (Grid 11) := box17503_10_gram1262_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1262_run16_eq : (box17503_10_gram1262_run8.bind (run row17503Orientation.signs 8 0x8094905292769285954354a1978193814381)) = box17503_10_gram1262_run16 := by decide +kernel

private def box17503_10_gram1262_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1262_run16.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_10_gram1262_run24 : Option (Grid 11) := box17503_10_gram1262_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1262_run24_eq : (box17503_10_gram1262_run16.bind (run row17503Orientation.signs 1 0x8094)) = box17503_10_gram1262_run24 := by decide +kernel

private theorem box17503_10_gram1262_run : box17503_10_gram1261_left.bind (run row17503Orientation.signs 25 0x8094905292769285954354a197819381438140817251903182a0215053a851a850a89184918387a184a1a3819381a0818031) = box17503_10_gram1262_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x8094905292769285954354a197819381438140817251903182a0215053a851a850a89184918387a184a1a3819381a0818031 box17503_10_gram1262_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x8094905292769285954354a197819381438140817251903182a0215053a851a850a8 box17503_10_gram1262_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x8094905292769285954354a1978193814381 box17503_10_gram1262_run16_eq (box17503_10_gram1262_run24_eq)))

def box17503_10_gram1262 : Tree 11 := .close 25 0x8094905292769285954354a197819381438140817251903182a0215053a851a850a89184918387a184a1a3819381a0818031
private theorem box17503_10_gram1262_checked : box17503_10_gram1262.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1261_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1262_run (by decide +kernel)

private def box17503_10_gram1263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1261_right.bind (run row17503Orientation.signs 8 0x84104098905292859543938182a0a285918354a1938143814081903182a053a851a850a89184918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_10_gram1263_run0 : Option (Grid 11) := box17503_10_gram1263_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1263_run0_eq : (box17503_10_gram1261_right.bind (run row17503Orientation.signs 8 0x84104098905292859543938182a0a285918354a1938143814081903182a053a851a850a89184918384a1a3819381a0818031)) = box17503_10_gram1263_run0 := by decide +kernel

private def box17503_10_gram1263_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1263_run0.bind (run row17503Orientation.signs 8 0x84104098905292859543938182a0a285918354a1938143814081903182a053a851a8))).map Grid.toRows)
private def box17503_10_gram1263_run8 : Option (Grid 11) := box17503_10_gram1263_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1263_run8_eq : (box17503_10_gram1263_run0.bind (run row17503Orientation.signs 8 0x84104098905292859543938182a0a285918354a1938143814081903182a053a851a8)) = box17503_10_gram1263_run8 := by decide +kernel

private def box17503_10_gram1263_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1263_run8.bind (run row17503Orientation.signs 8 0x84104098905292859543938182a0a2859183))).map Grid.toRows)
private def box17503_10_gram1263_run16 : Option (Grid 11) := box17503_10_gram1263_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1263_run16_eq : (box17503_10_gram1263_run8.bind (run row17503Orientation.signs 8 0x84104098905292859543938182a0a2859183)) = box17503_10_gram1263_run16 := by decide +kernel

private def box17503_10_gram1263_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1263_run16.bind (run row17503Orientation.signs 1 0x8410))).map Grid.toRows)
private def box17503_10_gram1263_run24 : Option (Grid 11) := box17503_10_gram1263_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1263_run24_eq : (box17503_10_gram1263_run16.bind (run row17503Orientation.signs 1 0x8410)) = box17503_10_gram1263_run24 := by decide +kernel

private theorem box17503_10_gram1263_run : box17503_10_gram1261_right.bind (run row17503Orientation.signs 25 0x84104098905292859543938182a0a285918354a1938143814081903182a053a851a850a89184918384a1a3819381a0818031) = box17503_10_gram1263_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x84104098905292859543938182a0a285918354a1938143814081903182a053a851a850a89184918384a1a3819381a0818031 box17503_10_gram1263_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x84104098905292859543938182a0a285918354a1938143814081903182a053a851a8 box17503_10_gram1263_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x84104098905292859543938182a0a2859183 box17503_10_gram1263_run16_eq (box17503_10_gram1263_run24_eq)))

def box17503_10_gram1263 : Tree 11 := .close 25 0x84104098905292859543938182a0a285918354a1938143814081903182a053a851a850a89184918384a1a3819381a0818031
private theorem box17503_10_gram1263_checked : box17503_10_gram1263.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1261_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1263_run (by decide +kernel)

def box17503_10_gram1261 : Tree 11 := .split 4 0x87a575a1a25151a8 1 8 (162490318342379) box17503_10_gram1262 box17503_10_gram1263
private theorem box17503_10_gram1261_checked : box17503_10_gram1261.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1260_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1261_run box17503_10_gram1261_left_eq box17503_10_gram1261_right_eq box17503_10_gram1262_checked box17503_10_gram1263_checked

private def box17503_10_gram1264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1260_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a087918387a19381904170a887a5918375a1a25151a8918484a140a1a081))).map Grid.toRows)
private def box17503_10_gram1264_run0 : Option (Grid 11) := box17503_10_gram1264_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1264_run0_eq : (box17503_10_gram1260_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a087918387a19381904170a887a5918375a1a25151a8918484a140a1a081)) = box17503_10_gram1264_run0 := by decide +kernel

private def box17503_10_gram1264_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1264_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a087918387a19381904170a887a5))).map Grid.toRows)
private def box17503_10_gram1264_run8 : Option (Grid 11) := box17503_10_gram1264_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1264_run8_eq : (box17503_10_gram1264_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a087918387a19381904170a887a5)) = box17503_10_gram1264_run8 := by decide +kernel

private def box17503_10_gram1264_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1264_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a285))).map Grid.toRows)
private def box17503_10_gram1264_run16 : Option (Grid 11) := box17503_10_gram1264_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1264_run16_eq : (box17503_10_gram1264_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a285)) = box17503_10_gram1264_run16 := by decide +kernel

private def box17503_10_gram1264_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1264_run16.bind (run row17503Orientation.signs 3 0xa28582a0a285))).map Grid.toRows)
private def box17503_10_gram1264_run24 : Option (Grid 11) := box17503_10_gram1264_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1264_run24_eq : (box17503_10_gram1264_run16.bind (run row17503Orientation.signs 3 0xa28582a0a285)) = box17503_10_gram1264_run24 := by decide +kernel

private theorem box17503_10_gram1264_run : box17503_10_gram1260_right.bind (run row17503Orientation.signs 27 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a087918387a19381904170a887a5918375a1a25151a8918484a140a1a081) = box17503_10_gram1264_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a087918387a19381904170a887a5918375a1a25151a8918484a140a1a081 box17503_10_gram1264_run0_eq (run_from_eq row17503Orientation.signs 8 11 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a087918387a19381904170a887a5 box17503_10_gram1264_run8_eq (run_from_eq row17503Orientation.signs 8 3 0xa28582a0a28582a0a28582a0a28582a0a28582a0a285 box17503_10_gram1264_run16_eq (box17503_10_gram1264_run24_eq)))

private def box17503_10_gram1264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1264_run24 0 0 1 8 (162490318342379) false).map Grid.toRows)
private def box17503_10_gram1264_left : Option (Grid 11) := box17503_10_gram1264_leftRows.map Grid.ofRows
private theorem box17503_10_gram1264_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1264_run24 0 0 1 8 (162490318342379) false = box17503_10_gram1264_left := by decide +kernel

private def box17503_10_gram1264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1264_run24 0 0 1 8 (162490318342379) true).map Grid.toRows)
private def box17503_10_gram1264_right : Option (Grid 11) := box17503_10_gram1264_rightRows.map Grid.ofRows
private theorem box17503_10_gram1264_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1264_run24 0 0 1 8 (162490318342379) true = box17503_10_gram1264_right := by decide +kernel

private def box17503_10_gram1265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1264_left.bind (run row17503Orientation.signs 8 0x92769285954354a1978193814381725184a082a021a075a853a851a8a08787a1a381a08140818031))).map Grid.toRows)
private def box17503_10_gram1265_run0 : Option (Grid 11) := box17503_10_gram1265_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1265_run0_eq : (box17503_10_gram1264_left.bind (run row17503Orientation.signs 8 0x92769285954354a1978193814381725184a082a021a075a853a851a8a08787a1a381a08140818031)) = box17503_10_gram1265_run0 := by decide +kernel

private def box17503_10_gram1265_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1265_run0.bind (run row17503Orientation.signs 8 0x92769285954354a1978193814381725184a082a021a075a8))).map Grid.toRows)
private def box17503_10_gram1265_run8 : Option (Grid 11) := box17503_10_gram1265_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1265_run8_eq : (box17503_10_gram1265_run0.bind (run row17503Orientation.signs 8 0x92769285954354a1978193814381725184a082a021a075a8)) = box17503_10_gram1265_run8 := by decide +kernel

private def box17503_10_gram1265_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1265_run8.bind (run row17503Orientation.signs 4 0x92769285954354a1))).map Grid.toRows)
private def box17503_10_gram1265_run16 : Option (Grid 11) := box17503_10_gram1265_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1265_run16_eq : (box17503_10_gram1265_run8.bind (run row17503Orientation.signs 4 0x92769285954354a1)) = box17503_10_gram1265_run16 := by decide +kernel

private theorem box17503_10_gram1265_run : box17503_10_gram1264_left.bind (run row17503Orientation.signs 20 0x92769285954354a1978193814381725184a082a021a075a853a851a8a08787a1a381a08140818031) = box17503_10_gram1265_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x92769285954354a1978193814381725184a082a021a075a853a851a8a08787a1a381a08140818031 box17503_10_gram1265_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x92769285954354a1978193814381725184a082a021a075a8 box17503_10_gram1265_run8_eq (box17503_10_gram1265_run16_eq))

def box17503_10_gram1265 : Tree 11 := .close 20 0x92769285954354a1978193814381725184a082a021a075a853a851a8a08787a1a381a08140818031
private theorem box17503_10_gram1265_checked : box17503_10_gram1265.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1264_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1265_run (by decide +kernel)

private def box17503_10_gram1266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1264_right.bind (run row17503Orientation.signs 8 0x9052904242a1a271429821a772969276a285928590849543976254a192a1a9819781938143814081725182a042a021a053a851a850a8a2859184918384a1a3819381a081803182a0))).map Grid.toRows)
private def box17503_10_gram1266_run0 : Option (Grid 11) := box17503_10_gram1266_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1266_run0_eq : (box17503_10_gram1264_right.bind (run row17503Orientation.signs 8 0x9052904242a1a271429821a772969276a285928590849543976254a192a1a9819781938143814081725182a042a021a053a851a850a8a2859184918384a1a3819381a081803182a0)) = box17503_10_gram1266_run0 := by decide +kernel

private def box17503_10_gram1266_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1266_run0.bind (run row17503Orientation.signs 8 0x9052904242a1a271429821a772969276a285928590849543976254a192a1a9819781938143814081725182a042a021a053a851a850a8a285))).map Grid.toRows)
private def box17503_10_gram1266_run8 : Option (Grid 11) := box17503_10_gram1266_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1266_run8_eq : (box17503_10_gram1266_run0.bind (run row17503Orientation.signs 8 0x9052904242a1a271429821a772969276a285928590849543976254a192a1a9819781938143814081725182a042a021a053a851a850a8a285)) = box17503_10_gram1266_run8 := by decide +kernel

private def box17503_10_gram1266_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1266_run8.bind (run row17503Orientation.signs 8 0x9052904242a1a271429821a772969276a285928590849543976254a192a1a9819781938143814081))).map Grid.toRows)
private def box17503_10_gram1266_run16 : Option (Grid 11) := box17503_10_gram1266_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1266_run16_eq : (box17503_10_gram1266_run8.bind (run row17503Orientation.signs 8 0x9052904242a1a271429821a772969276a285928590849543976254a192a1a9819781938143814081)) = box17503_10_gram1266_run16 := by decide +kernel

private def box17503_10_gram1266_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1266_run16.bind (run row17503Orientation.signs 8 0x9052904242a1a271429821a772969276a285928590849543))).map Grid.toRows)
private def box17503_10_gram1266_run24 : Option (Grid 11) := box17503_10_gram1266_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1266_run24_eq : (box17503_10_gram1266_run16.bind (run row17503Orientation.signs 8 0x9052904242a1a271429821a772969276a285928590849543)) = box17503_10_gram1266_run24 := by decide +kernel

private def box17503_10_gram1266_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1266_run24.bind (run row17503Orientation.signs 4 0x9052904242a1a271))).map Grid.toRows)
private def box17503_10_gram1266_run32 : Option (Grid 11) := box17503_10_gram1266_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1266_run32_eq : (box17503_10_gram1266_run24.bind (run row17503Orientation.signs 4 0x9052904242a1a271)) = box17503_10_gram1266_run32 := by decide +kernel

private theorem box17503_10_gram1266_run : box17503_10_gram1264_right.bind (run row17503Orientation.signs 36 0x9052904242a1a271429821a772969276a285928590849543976254a192a1a9819781938143814081725182a042a021a053a851a850a8a2859184918384a1a3819381a081803182a0) = box17503_10_gram1266_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x9052904242a1a271429821a772969276a285928590849543976254a192a1a9819781938143814081725182a042a021a053a851a850a8a2859184918384a1a3819381a081803182a0 box17503_10_gram1266_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x9052904242a1a271429821a772969276a285928590849543976254a192a1a9819781938143814081725182a042a021a053a851a850a8a285 box17503_10_gram1266_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x9052904242a1a271429821a772969276a285928590849543976254a192a1a9819781938143814081 box17503_10_gram1266_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x9052904242a1a271429821a772969276a285928590849543 box17503_10_gram1266_run24_eq (box17503_10_gram1266_run32_eq))))

def box17503_10_gram1266 : Tree 11 := .close 36 0x9052904242a1a271429821a772969276a285928590849543976254a192a1a9819781938143814081725182a042a021a053a851a850a8a2859184918384a1a3819381a081803182a0
private theorem box17503_10_gram1266_checked : box17503_10_gram1266.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1264_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1266_run (by decide +kernel)

def box17503_10_gram1264 : Tree 11 := .split 27 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a087918387a19381904170a887a5918375a1a25151a8918484a140a1a081 1 8 (162490318342379) box17503_10_gram1265 box17503_10_gram1266
private theorem box17503_10_gram1264_checked : box17503_10_gram1264.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1260_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1264_run box17503_10_gram1264_left_eq box17503_10_gram1264_right_eq box17503_10_gram1265_checked box17503_10_gram1266_checked

def box17503_10_gram1260 : Tree 11 := .split 0 0x0 8 10 (-61167687849078) box17503_10_gram1261 box17503_10_gram1264
private theorem box17503_10_gram1260_checked : box17503_10_gram1260.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1254_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1260_run box17503_10_gram1260_left_eq box17503_10_gram1260_right_eq box17503_10_gram1261_checked box17503_10_gram1264_checked

def box17503_10_gram1254 : Tree 11 := .split 3 0xa083a3818031 1 10 (111268983051703) box17503_10_gram1255 box17503_10_gram1260
theorem box17503_10_gram1254_checked : box17503_10_gram1254.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1253_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1254_run box17503_10_gram1254_left_eq box17503_10_gram1254_right_eq box17503_10_gram1255_checked box17503_10_gram1260_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
