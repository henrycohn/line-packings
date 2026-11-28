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
private theorem box17503_7_gram963_run : box17503_7_gram929_right.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram929_right :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram929_right

private def box17503_7_gram963_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram929_right 0 0 1 8 (173097215861337) false).map Grid.toRows)
private def box17503_7_gram963_left : Option (Grid 11) := box17503_7_gram963_leftRows.map Grid.ofRows
private theorem box17503_7_gram963_left_eq : splitChild? row17503Orientation.signs box17503_7_gram929_right 0 0 1 8 (173097215861337) false = box17503_7_gram963_left := by decide +kernel

private def box17503_7_gram963_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram929_right 0 0 1 8 (173097215861337) true).map Grid.toRows)
private def box17503_7_gram963_right : Option (Grid 11) := box17503_7_gram963_rightRows.map Grid.ofRows
private theorem box17503_7_gram963_right_eq : splitChild? row17503Orientation.signs box17503_7_gram929_right 0 0 1 8 (173097215861337) true = box17503_7_gram963_right := by decide +kernel

private def box17503_7_gram964_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram963_left.bind (run row17503Orientation.signs 5 0xa0819183a083a3818031))).map Grid.toRows)
private def box17503_7_gram964_run0 : Option (Grid 11) := box17503_7_gram964_run0Rows.map Grid.ofRows
private theorem box17503_7_gram964_run0_eq : (box17503_7_gram963_left.bind (run row17503Orientation.signs 5 0xa0819183a083a3818031)) = box17503_7_gram964_run0 := by decide +kernel

private theorem box17503_7_gram964_run : box17503_7_gram963_left.bind (run row17503Orientation.signs 5 0xa0819183a083a3818031) = box17503_7_gram964_run0 :=
  box17503_7_gram964_run0_eq

private def box17503_7_gram964_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram964_run0 0 0 8 10 (-58271646482077) false).map Grid.toRows)
private def box17503_7_gram964_left : Option (Grid 11) := box17503_7_gram964_leftRows.map Grid.ofRows
private theorem box17503_7_gram964_left_eq : splitChild? row17503Orientation.signs box17503_7_gram964_run0 0 0 8 10 (-58271646482077) false = box17503_7_gram964_left := by decide +kernel

private def box17503_7_gram964_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram964_run0 0 0 8 10 (-58271646482077) true).map Grid.toRows)
private def box17503_7_gram964_right : Option (Grid 11) := box17503_7_gram964_rightRows.map Grid.ofRows
private theorem box17503_7_gram964_right_eq : splitChild? row17503Orientation.signs box17503_7_gram964_run0 0 0 8 10 (-58271646482077) true = box17503_7_gram964_right := by decide +kernel

private def box17503_7_gram965_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram964_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a08787a1425187a575a154a1a25175a851a887a3))).map Grid.toRows)
private def box17503_7_gram965_run0 : Option (Grid 11) := box17503_7_gram965_run0Rows.map Grid.ofRows
private theorem box17503_7_gram965_run0_eq : (box17503_7_gram964_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a08787a1425187a575a154a1a25175a851a887a3)) = box17503_7_gram965_run0 := by decide +kernel

private def box17503_7_gram965_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram965_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a08787a1))).map Grid.toRows)
private def box17503_7_gram965_run8 : Option (Grid 11) := box17503_7_gram965_run8Rows.map Grid.ofRows
private theorem box17503_7_gram965_run8_eq : (box17503_7_gram965_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a08787a1)) = box17503_7_gram965_run8 := by decide +kernel

private theorem box17503_7_gram965_run : box17503_7_gram964_left.bind (run row17503Orientation.signs 16 0xa28582a0a28582a0a28582a0a08787a1425187a575a154a1a25175a851a887a3) = box17503_7_gram965_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0xa28582a0a28582a0a28582a0a08787a1425187a575a154a1a25175a851a887a3 box17503_7_gram965_run0_eq (box17503_7_gram965_run8_eq)

private def box17503_7_gram965_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram965_run8 0 0 1 10 (108957103927980) false).map Grid.toRows)
private def box17503_7_gram965_left : Option (Grid 11) := box17503_7_gram965_leftRows.map Grid.ofRows
private theorem box17503_7_gram965_left_eq : splitChild? row17503Orientation.signs box17503_7_gram965_run8 0 0 1 10 (108957103927980) false = box17503_7_gram965_left := by decide +kernel

private def box17503_7_gram965_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram965_run8 0 0 1 10 (108957103927980) true).map Grid.toRows)
private def box17503_7_gram965_right : Option (Grid 11) := box17503_7_gram965_rightRows.map Grid.ofRows
private theorem box17503_7_gram965_right_eq : splitChild? row17503Orientation.signs box17503_7_gram965_run8 0 0 1 10 (108957103927980) true = box17503_7_gram965_right := by decide +kernel

private def box17503_7_gram966_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram965_left.bind (run row17503Orientation.signs 8 0x4298927692a142a1a9819781725184a082a021a0a087a285918487a175a184a140a1a08182a0))).map Grid.toRows)
private def box17503_7_gram966_run0 : Option (Grid 11) := box17503_7_gram966_run0Rows.map Grid.ofRows
private theorem box17503_7_gram966_run0_eq : (box17503_7_gram965_left.bind (run row17503Orientation.signs 8 0x4298927692a142a1a9819781725184a082a021a0a087a285918487a175a184a140a1a08182a0)) = box17503_7_gram966_run0 := by decide +kernel

private def box17503_7_gram966_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram966_run0.bind (run row17503Orientation.signs 8 0x4298927692a142a1a9819781725184a082a021a0a087))).map Grid.toRows)
private def box17503_7_gram966_run8 : Option (Grid 11) := box17503_7_gram966_run8Rows.map Grid.ofRows
private theorem box17503_7_gram966_run8_eq : (box17503_7_gram966_run0.bind (run row17503Orientation.signs 8 0x4298927692a142a1a9819781725184a082a021a0a087)) = box17503_7_gram966_run8 := by decide +kernel

private def box17503_7_gram966_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram966_run8.bind (run row17503Orientation.signs 3 0x4298927692a1))).map Grid.toRows)
private def box17503_7_gram966_run16 : Option (Grid 11) := box17503_7_gram966_run16Rows.map Grid.ofRows
private theorem box17503_7_gram966_run16_eq : (box17503_7_gram966_run8.bind (run row17503Orientation.signs 3 0x4298927692a1)) = box17503_7_gram966_run16 := by decide +kernel

private theorem box17503_7_gram966_run : box17503_7_gram965_left.bind (run row17503Orientation.signs 19 0x4298927692a142a1a9819781725184a082a021a0a087a285918487a175a184a140a1a08182a0) = box17503_7_gram966_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x4298927692a142a1a9819781725184a082a021a0a087a285918487a175a184a140a1a08182a0 box17503_7_gram966_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x4298927692a142a1a9819781725184a082a021a0a087 box17503_7_gram966_run8_eq (box17503_7_gram966_run16_eq))

def box17503_7_gram966 : Tree 11 := .close 19 0x4298927692a142a1a9819781725184a082a021a0a087a285918487a175a184a140a1a08182a0
private theorem box17503_7_gram966_checked : box17503_7_gram966.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram965_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram966_run (by decide +kernel)

private def box17503_7_gram967_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram965_right.bind (run row17503Orientation.signs 8 0x72a1a2859183938182a021a0a2859183938182a0a28554a182a053a851a8a285918484a1a37182a0))).map Grid.toRows)
private def box17503_7_gram967_run0 : Option (Grid 11) := box17503_7_gram967_run0Rows.map Grid.ofRows
private theorem box17503_7_gram967_run0_eq : (box17503_7_gram965_right.bind (run row17503Orientation.signs 8 0x72a1a2859183938182a021a0a2859183938182a0a28554a182a053a851a8a285918484a1a37182a0)) = box17503_7_gram967_run0 := by decide +kernel

private def box17503_7_gram967_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram967_run0.bind (run row17503Orientation.signs 8 0x72a1a2859183938182a021a0a2859183938182a0a28554a1))).map Grid.toRows)
private def box17503_7_gram967_run8 : Option (Grid 11) := box17503_7_gram967_run8Rows.map Grid.ofRows
private theorem box17503_7_gram967_run8_eq : (box17503_7_gram967_run0.bind (run row17503Orientation.signs 8 0x72a1a2859183938182a021a0a2859183938182a0a28554a1)) = box17503_7_gram967_run8 := by decide +kernel

private def box17503_7_gram967_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram967_run8.bind (run row17503Orientation.signs 4 0x72a1a28591839381))).map Grid.toRows)
private def box17503_7_gram967_run16 : Option (Grid 11) := box17503_7_gram967_run16Rows.map Grid.ofRows
private theorem box17503_7_gram967_run16_eq : (box17503_7_gram967_run8.bind (run row17503Orientation.signs 4 0x72a1a28591839381)) = box17503_7_gram967_run16 := by decide +kernel

private theorem box17503_7_gram967_run : box17503_7_gram965_right.bind (run row17503Orientation.signs 20 0x72a1a2859183938182a021a0a2859183938182a0a28554a182a053a851a8a285918484a1a37182a0) = box17503_7_gram967_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x72a1a2859183938182a021a0a2859183938182a0a28554a182a053a851a8a285918484a1a37182a0 box17503_7_gram967_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x72a1a2859183938182a021a0a2859183938182a0a28554a1 box17503_7_gram967_run8_eq (box17503_7_gram967_run16_eq))

private def box17503_7_gram967_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram967_run16 0 0 1 8 (160817496562848) false).map Grid.toRows)
private def box17503_7_gram967_left : Option (Grid 11) := box17503_7_gram967_leftRows.map Grid.ofRows
private theorem box17503_7_gram967_left_eq : splitChild? row17503Orientation.signs box17503_7_gram967_run16 0 0 1 8 (160817496562848) false = box17503_7_gram967_left := by decide +kernel

private def box17503_7_gram967_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram967_run16 0 0 1 8 (160817496562848) true).map Grid.toRows)
private def box17503_7_gram967_right : Option (Grid 11) := box17503_7_gram967_rightRows.map Grid.ofRows
private theorem box17503_7_gram967_right_eq : splitChild? row17503Orientation.signs box17503_7_gram967_run16 0 0 1 8 (160817496562848) true = box17503_7_gram967_right := by decide +kernel

private def box17503_7_gram968_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram967_left.bind (run row17503Orientation.signs 8 0xa24121a021a94298927692859184954384a1a981978193814381a0818031))).map Grid.toRows)
private def box17503_7_gram968_run0 : Option (Grid 11) := box17503_7_gram968_run0Rows.map Grid.ofRows
private theorem box17503_7_gram968_run0_eq : (box17503_7_gram967_left.bind (run row17503Orientation.signs 8 0xa24121a021a94298927692859184954384a1a981978193814381a0818031)) = box17503_7_gram968_run0 := by decide +kernel

private def box17503_7_gram968_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram968_run0.bind (run row17503Orientation.signs 7 0xa24121a021a94298927692859184))).map Grid.toRows)
private def box17503_7_gram968_run8 : Option (Grid 11) := box17503_7_gram968_run8Rows.map Grid.ofRows
private theorem box17503_7_gram968_run8_eq : (box17503_7_gram968_run0.bind (run row17503Orientation.signs 7 0xa24121a021a94298927692859184)) = box17503_7_gram968_run8 := by decide +kernel

private theorem box17503_7_gram968_run : box17503_7_gram967_left.bind (run row17503Orientation.signs 15 0xa24121a021a94298927692859184954384a1a981978193814381a0818031) = box17503_7_gram968_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa24121a021a94298927692859184954384a1a981978193814381a0818031 box17503_7_gram968_run0_eq (box17503_7_gram968_run8_eq)

def box17503_7_gram968 : Tree 11 := .close 15 0xa24121a021a94298927692859184954384a1a981978193814381a0818031
private theorem box17503_7_gram968_checked : box17503_7_gram968.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram967_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram968_run (by decide +kernel)

private def box17503_7_gram969_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram967_right.bind (run row17503Orientation.signs 8 0x92769285954354a1978193814381725182a021a053a851a89184918384a1a381a0818031))).map Grid.toRows)
private def box17503_7_gram969_run0 : Option (Grid 11) := box17503_7_gram969_run0Rows.map Grid.ofRows
private theorem box17503_7_gram969_run0_eq : (box17503_7_gram967_right.bind (run row17503Orientation.signs 8 0x92769285954354a1978193814381725182a021a053a851a89184918384a1a381a0818031)) = box17503_7_gram969_run0 := by decide +kernel

private def box17503_7_gram969_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram969_run0.bind (run row17503Orientation.signs 8 0x92769285954354a1978193814381725182a021a0))).map Grid.toRows)
private def box17503_7_gram969_run8 : Option (Grid 11) := box17503_7_gram969_run8Rows.map Grid.ofRows
private theorem box17503_7_gram969_run8_eq : (box17503_7_gram969_run0.bind (run row17503Orientation.signs 8 0x92769285954354a1978193814381725182a021a0)) = box17503_7_gram969_run8 := by decide +kernel

private def box17503_7_gram969_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram969_run8.bind (run row17503Orientation.signs 2 0x92769285))).map Grid.toRows)
private def box17503_7_gram969_run16 : Option (Grid 11) := box17503_7_gram969_run16Rows.map Grid.ofRows
private theorem box17503_7_gram969_run16_eq : (box17503_7_gram969_run8.bind (run row17503Orientation.signs 2 0x92769285)) = box17503_7_gram969_run16 := by decide +kernel

private theorem box17503_7_gram969_run : box17503_7_gram967_right.bind (run row17503Orientation.signs 18 0x92769285954354a1978193814381725182a021a053a851a89184918384a1a381a0818031) = box17503_7_gram969_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x92769285954354a1978193814381725182a021a053a851a89184918384a1a381a0818031 box17503_7_gram969_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x92769285954354a1978193814381725182a021a0 box17503_7_gram969_run8_eq (box17503_7_gram969_run16_eq))

def box17503_7_gram969 : Tree 11 := .close 18 0x92769285954354a1978193814381725182a021a053a851a89184918384a1a381a0818031
private theorem box17503_7_gram969_checked : box17503_7_gram969.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram967_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram969_run (by decide +kernel)

def box17503_7_gram967 : Tree 11 := .split 20 0x72a1a2859183938182a021a0a2859183938182a0a28554a182a053a851a8a285918484a1a37182a0 1 8 (160817496562848) box17503_7_gram968 box17503_7_gram969
private theorem box17503_7_gram967_checked : box17503_7_gram967.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram965_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram967_run box17503_7_gram967_left_eq box17503_7_gram967_right_eq box17503_7_gram968_checked box17503_7_gram969_checked

def box17503_7_gram965 : Tree 11 := .split 16 0xa28582a0a28582a0a28582a0a08787a1425187a575a154a1a25175a851a887a3 1 10 (108957103927980) box17503_7_gram966 box17503_7_gram967
private theorem box17503_7_gram965_checked : box17503_7_gram965.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram964_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram965_run box17503_7_gram965_left_eq box17503_7_gram965_right_eq box17503_7_gram966_checked box17503_7_gram967_checked

private def box17503_7_gram970_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram964_right.bind (run row17503Orientation.signs 8 0x42969276a28572a182a021a0a28582a0a28582a0a28582a0a087a2859781425182a070a850a8a087a285918387a19381745182a0a08787a5918375a154a19381a25175a851a8918487a384a1a081))).map Grid.toRows)
private def box17503_7_gram970_run0 : Option (Grid 11) := box17503_7_gram970_run0Rows.map Grid.ofRows
private theorem box17503_7_gram970_run0_eq : (box17503_7_gram964_right.bind (run row17503Orientation.signs 8 0x42969276a28572a182a021a0a28582a0a28582a0a28582a0a087a2859781425182a070a850a8a087a285918387a19381745182a0a08787a5918375a154a19381a25175a851a8918487a384a1a081)) = box17503_7_gram970_run0 := by decide +kernel

private def box17503_7_gram970_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram970_run0.bind (run row17503Orientation.signs 8 0x42969276a28572a182a021a0a28582a0a28582a0a28582a0a087a2859781425182a070a850a8a087a285918387a19381745182a0a08787a5918375a154a1))).map Grid.toRows)
private def box17503_7_gram970_run8 : Option (Grid 11) := box17503_7_gram970_run8Rows.map Grid.ofRows
private theorem box17503_7_gram970_run8_eq : (box17503_7_gram970_run0.bind (run row17503Orientation.signs 8 0x42969276a28572a182a021a0a28582a0a28582a0a28582a0a087a2859781425182a070a850a8a087a285918387a19381745182a0a08787a5918375a154a1)) = box17503_7_gram970_run8 := by decide +kernel

private def box17503_7_gram970_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram970_run8.bind (run row17503Orientation.signs 8 0x42969276a28572a182a021a0a28582a0a28582a0a28582a0a087a2859781425182a070a850a8a087a285918387a1))).map Grid.toRows)
private def box17503_7_gram970_run16 : Option (Grid 11) := box17503_7_gram970_run16Rows.map Grid.ofRows
private theorem box17503_7_gram970_run16_eq : (box17503_7_gram970_run8.bind (run row17503Orientation.signs 8 0x42969276a28572a182a021a0a28582a0a28582a0a28582a0a087a2859781425182a070a850a8a087a285918387a1)) = box17503_7_gram970_run16 := by decide +kernel

private def box17503_7_gram970_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram970_run16.bind (run row17503Orientation.signs 8 0x42969276a28572a182a021a0a28582a0a28582a0a28582a0a087a2859781))).map Grid.toRows)
private def box17503_7_gram970_run24 : Option (Grid 11) := box17503_7_gram970_run24Rows.map Grid.ofRows
private theorem box17503_7_gram970_run24_eq : (box17503_7_gram970_run16.bind (run row17503Orientation.signs 8 0x42969276a28572a182a021a0a28582a0a28582a0a28582a0a087a2859781)) = box17503_7_gram970_run24 := by decide +kernel

private def box17503_7_gram970_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram970_run24.bind (run row17503Orientation.signs 7 0x42969276a28572a182a021a0a285))).map Grid.toRows)
private def box17503_7_gram970_run32 : Option (Grid 11) := box17503_7_gram970_run32Rows.map Grid.ofRows
private theorem box17503_7_gram970_run32_eq : (box17503_7_gram970_run24.bind (run row17503Orientation.signs 7 0x42969276a28572a182a021a0a285)) = box17503_7_gram970_run32 := by decide +kernel

private theorem box17503_7_gram970_run : box17503_7_gram964_right.bind (run row17503Orientation.signs 39 0x42969276a28572a182a021a0a28582a0a28582a0a28582a0a087a2859781425182a070a850a8a087a285918387a19381745182a0a08787a5918375a154a19381a25175a851a8918487a384a1a081) = box17503_7_gram970_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x42969276a28572a182a021a0a28582a0a28582a0a28582a0a087a2859781425182a070a850a8a087a285918387a19381745182a0a08787a5918375a154a19381a25175a851a8918487a384a1a081 box17503_7_gram970_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x42969276a28572a182a021a0a28582a0a28582a0a28582a0a087a2859781425182a070a850a8a087a285918387a19381745182a0a08787a5918375a154a1 box17503_7_gram970_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x42969276a28572a182a021a0a28582a0a28582a0a28582a0a087a2859781425182a070a850a8a087a285918387a1 box17503_7_gram970_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x42969276a28572a182a021a0a28582a0a28582a0a28582a0a087a2859781 box17503_7_gram970_run24_eq (box17503_7_gram970_run32_eq))))

private def box17503_7_gram970_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram970_run32 0 0 1 10 (108957103927980) false).map Grid.toRows)
private def box17503_7_gram970_left : Option (Grid 11) := box17503_7_gram970_leftRows.map Grid.ofRows
private theorem box17503_7_gram970_left_eq : splitChild? row17503Orientation.signs box17503_7_gram970_run32 0 0 1 10 (108957103927980) false = box17503_7_gram970_left := by decide +kernel

private def box17503_7_gram970_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram970_run32 0 0 1 10 (108957103927980) true).map Grid.toRows)
private def box17503_7_gram970_right : Option (Grid 11) := box17503_7_gram970_rightRows.map Grid.ofRows
private theorem box17503_7_gram970_right_eq : splitChild? row17503Orientation.signs box17503_7_gram970_run32 0 0 1 10 (108957103927980) true = box17503_7_gram970_right := by decide +kernel

private def box17503_7_gram971_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram970_left.bind (run row17503Orientation.signs 8 0x927697a492a4a974976274a192a172a142a1a92121a0))).map Grid.toRows)
private def box17503_7_gram971_run0 : Option (Grid 11) := box17503_7_gram971_run0Rows.map Grid.ofRows
private theorem box17503_7_gram971_run0_eq : (box17503_7_gram970_left.bind (run row17503Orientation.signs 8 0x927697a492a4a974976274a192a172a142a1a92121a0)) = box17503_7_gram971_run0 := by decide +kernel

private def box17503_7_gram971_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram971_run0.bind (run row17503Orientation.signs 3 0x927697a492a4))).map Grid.toRows)
private def box17503_7_gram971_run8 : Option (Grid 11) := box17503_7_gram971_run8Rows.map Grid.ofRows
private theorem box17503_7_gram971_run8_eq : (box17503_7_gram971_run0.bind (run row17503Orientation.signs 3 0x927697a492a4)) = box17503_7_gram971_run8 := by decide +kernel

private theorem box17503_7_gram971_run : box17503_7_gram970_left.bind (run row17503Orientation.signs 11 0x927697a492a4a974976274a192a172a142a1a92121a0) = box17503_7_gram971_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x927697a492a4a974976274a192a172a142a1a92121a0 box17503_7_gram971_run0_eq (box17503_7_gram971_run8_eq)

def box17503_7_gram971 : Tree 11 := .close 11 0x927697a492a4a974976274a192a172a142a1a92121a0
private theorem box17503_7_gram971_checked : box17503_7_gram971.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram970_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram971_run (by decide +kernel)

private def box17503_7_gram972_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram970_right.bind (run row17503Orientation.signs 8 0x8094905295a192a19041a92192769184a97484a174a172a140a1))).map Grid.toRows)
private def box17503_7_gram972_run0 : Option (Grid 11) := box17503_7_gram972_run0Rows.map Grid.ofRows
private theorem box17503_7_gram972_run0_eq : (box17503_7_gram970_right.bind (run row17503Orientation.signs 8 0x8094905295a192a19041a92192769184a97484a174a172a140a1)) = box17503_7_gram972_run0 := by decide +kernel

private def box17503_7_gram972_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram972_run0.bind (run row17503Orientation.signs 5 0x8094905295a192a19041))).map Grid.toRows)
private def box17503_7_gram972_run8 : Option (Grid 11) := box17503_7_gram972_run8Rows.map Grid.ofRows
private theorem box17503_7_gram972_run8_eq : (box17503_7_gram972_run0.bind (run row17503Orientation.signs 5 0x8094905295a192a19041)) = box17503_7_gram972_run8 := by decide +kernel

private theorem box17503_7_gram972_run : box17503_7_gram970_right.bind (run row17503Orientation.signs 13 0x8094905295a192a19041a92192769184a97484a174a172a140a1) = box17503_7_gram972_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x8094905295a192a19041a92192769184a97484a174a172a140a1 box17503_7_gram972_run0_eq (box17503_7_gram972_run8_eq)

def box17503_7_gram972 : Tree 11 := .close 13 0x8094905295a192a19041a92192769184a97484a174a172a140a1
private theorem box17503_7_gram972_checked : box17503_7_gram972.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram970_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram972_run (by decide +kernel)

def box17503_7_gram970 : Tree 11 := .split 39 0x42969276a28572a182a021a0a28582a0a28582a0a28582a0a087a2859781425182a070a850a8a087a285918387a19381745182a0a08787a5918375a154a19381a25175a851a8918487a384a1a081 1 10 (108957103927980) box17503_7_gram971 box17503_7_gram972
private theorem box17503_7_gram970_checked : box17503_7_gram970.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram964_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram970_run box17503_7_gram970_left_eq box17503_7_gram970_right_eq box17503_7_gram971_checked box17503_7_gram972_checked

def box17503_7_gram964 : Tree 11 := .split 5 0xa0819183a083a3818031 8 10 (-58271646482077) box17503_7_gram965 box17503_7_gram970
private theorem box17503_7_gram964_checked : box17503_7_gram964.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram963_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram964_run box17503_7_gram964_left_eq box17503_7_gram964_right_eq box17503_7_gram965_checked box17503_7_gram970_checked

private def box17503_7_gram973_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram963_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_7_gram973_run0 : Option (Grid 11) := box17503_7_gram973_run0Rows.map Grid.ofRows
private theorem box17503_7_gram973_run0_eq : (box17503_7_gram963_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_7_gram973_run0 := by decide +kernel

private theorem box17503_7_gram973_run : box17503_7_gram963_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_7_gram973_run0 :=
  box17503_7_gram973_run0_eq

private def box17503_7_gram973_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram973_run0 0 0 8 10 (-58271646482077) false).map Grid.toRows)
private def box17503_7_gram973_left : Option (Grid 11) := box17503_7_gram973_leftRows.map Grid.ofRows
private theorem box17503_7_gram973_left_eq : splitChild? row17503Orientation.signs box17503_7_gram973_run0 0 0 8 10 (-58271646482077) false = box17503_7_gram973_left := by decide +kernel

private def box17503_7_gram973_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram973_run0 0 0 8 10 (-58271646482077) true).map Grid.toRows)
private def box17503_7_gram973_right : Option (Grid 11) := box17503_7_gram973_rightRows.map Grid.ofRows
private theorem box17503_7_gram973_right_eq : splitChild? row17503Orientation.signs box17503_7_gram973_run0 0 0 8 10 (-58271646482077) true = box17503_7_gram973_right := by decide +kernel

private theorem box17503_7_gram974_run : box17503_7_gram973_left.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram973_left :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram973_left

private def box17503_7_gram974_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram973_left 0 0 1 10 (108957103927980) false).map Grid.toRows)
private def box17503_7_gram974_left : Option (Grid 11) := box17503_7_gram974_leftRows.map Grid.ofRows
private theorem box17503_7_gram974_left_eq : splitChild? row17503Orientation.signs box17503_7_gram973_left 0 0 1 10 (108957103927980) false = box17503_7_gram974_left := by decide +kernel

private def box17503_7_gram974_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram973_left 0 0 1 10 (108957103927980) true).map Grid.toRows)
private def box17503_7_gram974_right : Option (Grid 11) := box17503_7_gram974_rightRows.map Grid.ofRows
private theorem box17503_7_gram974_right_eq : splitChild? row17503Orientation.signs box17503_7_gram973_left 0 0 1 10 (108957103927980) true = box17503_7_gram974_right := by decide +kernel

private def box17503_7_gram975_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram974_left.bind (run row17503Orientation.signs 5 0x87a575a151a8a083a381))).map Grid.toRows)
private def box17503_7_gram975_run0 : Option (Grid 11) := box17503_7_gram975_run0Rows.map Grid.ofRows
private theorem box17503_7_gram975_run0_eq : (box17503_7_gram974_left.bind (run row17503Orientation.signs 5 0x87a575a151a8a083a381)) = box17503_7_gram975_run0 := by decide +kernel

private theorem box17503_7_gram975_run : box17503_7_gram974_left.bind (run row17503Orientation.signs 5 0x87a575a151a8a083a381) = box17503_7_gram975_run0 :=
  box17503_7_gram975_run0_eq

private def box17503_7_gram975_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram975_run0 0 0 1 8 (185376935159826) false).map Grid.toRows)
private def box17503_7_gram975_left : Option (Grid 11) := box17503_7_gram975_leftRows.map Grid.ofRows
private theorem box17503_7_gram975_left_eq : splitChild? row17503Orientation.signs box17503_7_gram975_run0 0 0 1 8 (185376935159826) false = box17503_7_gram975_left := by decide +kernel

private def box17503_7_gram975_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram975_run0 0 0 1 8 (185376935159826) true).map Grid.toRows)
private def box17503_7_gram975_right : Option (Grid 11) := box17503_7_gram975_rightRows.map Grid.ofRows
private theorem box17503_7_gram975_right_eq : splitChild? row17503Orientation.signs box17503_7_gram975_run0 0 0 1 8 (185376935159826) true = box17503_7_gram975_right := by decide +kernel

private def box17503_7_gram976_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram975_left.bind (run row17503Orientation.signs 8 0x8094905292a1a251a941927697859183954375a154a193814381408172519031215075a853a851a850a89184918387a184a1a3819381a0818031))).map Grid.toRows)
private def box17503_7_gram976_run0 : Option (Grid 11) := box17503_7_gram976_run0Rows.map Grid.ofRows
private theorem box17503_7_gram976_run0_eq : (box17503_7_gram975_left.bind (run row17503Orientation.signs 8 0x8094905292a1a251a941927697859183954375a154a193814381408172519031215075a853a851a850a89184918387a184a1a3819381a0818031)) = box17503_7_gram976_run0 := by decide +kernel

private def box17503_7_gram976_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram976_run0.bind (run row17503Orientation.signs 8 0x8094905292a1a251a941927697859183954375a154a193814381408172519031215075a853a851a850a8))).map Grid.toRows)
private def box17503_7_gram976_run8 : Option (Grid 11) := box17503_7_gram976_run8Rows.map Grid.ofRows
private theorem box17503_7_gram976_run8_eq : (box17503_7_gram976_run0.bind (run row17503Orientation.signs 8 0x8094905292a1a251a941927697859183954375a154a193814381408172519031215075a853a851a850a8)) = box17503_7_gram976_run8 := by decide +kernel

private def box17503_7_gram976_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram976_run8.bind (run row17503Orientation.signs 8 0x8094905292a1a251a941927697859183954375a154a193814381))).map Grid.toRows)
private def box17503_7_gram976_run16 : Option (Grid 11) := box17503_7_gram976_run16Rows.map Grid.ofRows
private theorem box17503_7_gram976_run16_eq : (box17503_7_gram976_run8.bind (run row17503Orientation.signs 8 0x8094905292a1a251a941927697859183954375a154a193814381)) = box17503_7_gram976_run16 := by decide +kernel

private def box17503_7_gram976_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram976_run16.bind (run row17503Orientation.signs 5 0x8094905292a1a251a941))).map Grid.toRows)
private def box17503_7_gram976_run24 : Option (Grid 11) := box17503_7_gram976_run24Rows.map Grid.ofRows
private theorem box17503_7_gram976_run24_eq : (box17503_7_gram976_run16.bind (run row17503Orientation.signs 5 0x8094905292a1a251a941)) = box17503_7_gram976_run24 := by decide +kernel

private theorem box17503_7_gram976_run : box17503_7_gram975_left.bind (run row17503Orientation.signs 29 0x8094905292a1a251a941927697859183954375a154a193814381408172519031215075a853a851a850a89184918387a184a1a3819381a0818031) = box17503_7_gram976_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x8094905292a1a251a941927697859183954375a154a193814381408172519031215075a853a851a850a89184918387a184a1a3819381a0818031 box17503_7_gram976_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x8094905292a1a251a941927697859183954375a154a193814381408172519031215075a853a851a850a8 box17503_7_gram976_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x8094905292a1a251a941927697859183954375a154a193814381 box17503_7_gram976_run16_eq (box17503_7_gram976_run24_eq)))

def box17503_7_gram976 : Tree 11 := .close 29 0x8094905292a1a251a941927697859183954375a154a193814381408172519031215075a853a851a850a89184918387a184a1a3819381a0818031
private theorem box17503_7_gram976_checked : box17503_7_gram976.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram975_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram976_run (by decide +kernel)

private def box17503_7_gram977_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram975_right.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a1a941729692859183954393a853a87251a94121a0a2859183938182a0a2859183938182a0918354a193814381a25191a851a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_7_gram977_run0 : Option (Grid 11) := box17503_7_gram977_run0Rows.map Grid.ofRows
private theorem box17503_7_gram977_run0_eq : (box17503_7_gram975_right.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a1a941729692859183954393a853a87251a94121a0a2859183938182a0a2859183938182a0918354a193814381a25191a851a8918484a1a381a0818031)) = box17503_7_gram977_run0 := by decide +kernel

private def box17503_7_gram977_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram977_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a1a941729692859183954393a853a87251a94121a0a2859183938182a0a2859183938182a0918354a193814381))).map Grid.toRows)
private def box17503_7_gram977_run8 : Option (Grid 11) := box17503_7_gram977_run8Rows.map Grid.ofRows
private theorem box17503_7_gram977_run8_eq : (box17503_7_gram977_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a1a941729692859183954393a853a87251a94121a0a2859183938182a0a2859183938182a0918354a193814381)) = box17503_7_gram977_run8 := by decide +kernel

private def box17503_7_gram977_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram977_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a1a941729692859183954393a853a87251a94121a0a2859183938182a0))).map Grid.toRows)
private def box17503_7_gram977_run16 : Option (Grid 11) := box17503_7_gram977_run16Rows.map Grid.ofRows
private theorem box17503_7_gram977_run16_eq : (box17503_7_gram977_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a1a941729692859183954393a853a87251a94121a0a2859183938182a0)) = box17503_7_gram977_run16 := by decide +kernel

private def box17503_7_gram977_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram977_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a1a941729692859183954393a8))).map Grid.toRows)
private def box17503_7_gram977_run24 : Option (Grid 11) := box17503_7_gram977_run24Rows.map Grid.ofRows
private theorem box17503_7_gram977_run24_eq : (box17503_7_gram977_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a1a941729692859183954393a8)) = box17503_7_gram977_run24 := by decide +kernel

private def box17503_7_gram977_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram977_run24.bind (run row17503Orientation.signs 4 0x21a7219772969276))).map Grid.toRows)
private def box17503_7_gram977_run32 : Option (Grid 11) := box17503_7_gram977_run32Rows.map Grid.ofRows
private theorem box17503_7_gram977_run32_eq : (box17503_7_gram977_run24.bind (run row17503Orientation.signs 4 0x21a7219772969276)) = box17503_7_gram977_run32 := by decide +kernel

private theorem box17503_7_gram977_run : box17503_7_gram975_right.bind (run row17503Orientation.signs 36 0x21a7219772969276976297a1a941729692859183954393a853a87251a94121a0a2859183938182a0a2859183938182a0918354a193814381a25191a851a8918484a1a381a0818031) = box17503_7_gram977_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x21a7219772969276976297a1a941729692859183954393a853a87251a94121a0a2859183938182a0a2859183938182a0918354a193814381a25191a851a8918484a1a381a0818031 box17503_7_gram977_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x21a7219772969276976297a1a941729692859183954393a853a87251a94121a0a2859183938182a0a2859183938182a0918354a193814381 box17503_7_gram977_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x21a7219772969276976297a1a941729692859183954393a853a87251a94121a0a2859183938182a0 box17503_7_gram977_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x21a7219772969276976297a1a941729692859183954393a8 box17503_7_gram977_run24_eq (box17503_7_gram977_run32_eq))))

def box17503_7_gram977 : Tree 11 := .close 36 0x21a7219772969276976297a1a941729692859183954393a853a87251a94121a0a2859183938182a0a2859183938182a0918354a193814381a25191a851a8918484a1a381a0818031
private theorem box17503_7_gram977_checked : box17503_7_gram977.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram975_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram977_run (by decide +kernel)

def box17503_7_gram975 : Tree 11 := .split 5 0x87a575a151a8a083a381 1 8 (185376935159826) box17503_7_gram976 box17503_7_gram977
private theorem box17503_7_gram975_checked : box17503_7_gram975.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram974_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram975_run box17503_7_gram975_left_eq box17503_7_gram975_right_eq box17503_7_gram976_checked box17503_7_gram977_checked

private def box17503_7_gram978_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram974_right.bind (run row17503Orientation.signs 2 0x91a891a4))).map Grid.toRows)
private def box17503_7_gram978_run0 : Option (Grid 11) := box17503_7_gram978_run0Rows.map Grid.ofRows
private theorem box17503_7_gram978_run0_eq : (box17503_7_gram974_right.bind (run row17503Orientation.signs 2 0x91a891a4)) = box17503_7_gram978_run0 := by decide +kernel

private theorem box17503_7_gram978_run : box17503_7_gram974_right.bind (run row17503Orientation.signs 2 0x91a891a4) = box17503_7_gram978_run0 :=
  box17503_7_gram978_run0_eq

private def box17503_7_gram978_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram978_run0 0 0 1 8 (185376935159826) false).map Grid.toRows)
private def box17503_7_gram978_left : Option (Grid 11) := box17503_7_gram978_leftRows.map Grid.ofRows
private theorem box17503_7_gram978_left_eq : splitChild? row17503Orientation.signs box17503_7_gram978_run0 0 0 1 8 (185376935159826) false = box17503_7_gram978_left := by decide +kernel

private def box17503_7_gram978_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram978_run0 0 0 1 8 (185376935159826) true).map Grid.toRows)
private def box17503_7_gram978_right : Option (Grid 11) := box17503_7_gram978_rightRows.map Grid.ofRows
private theorem box17503_7_gram978_right_eq : splitChild? row17503Orientation.signs box17503_7_gram978_run0 0 0 1 8 (185376935159826) true = box17503_7_gram978_right := by decide +kernel

private def box17503_7_gram979_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram978_left.bind (run row17503Orientation.signs 8 0x908490a24081a940841040989052a2859285954382a093a8a285a94182a09084918354a193814381a251903153a851a850a8918484a140a1a3819381a0818031))).map Grid.toRows)
private def box17503_7_gram979_run0 : Option (Grid 11) := box17503_7_gram979_run0Rows.map Grid.ofRows
private theorem box17503_7_gram979_run0_eq : (box17503_7_gram978_left.bind (run row17503Orientation.signs 8 0x908490a24081a940841040989052a2859285954382a093a8a285a94182a09084918354a193814381a251903153a851a850a8918484a140a1a3819381a0818031)) = box17503_7_gram979_run0 := by decide +kernel

private def box17503_7_gram979_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram979_run0.bind (run row17503Orientation.signs 8 0x908490a24081a940841040989052a2859285954382a093a8a285a94182a09084918354a193814381a251903153a851a8))).map Grid.toRows)
private def box17503_7_gram979_run8 : Option (Grid 11) := box17503_7_gram979_run8Rows.map Grid.ofRows
private theorem box17503_7_gram979_run8_eq : (box17503_7_gram979_run0.bind (run row17503Orientation.signs 8 0x908490a24081a940841040989052a2859285954382a093a8a285a94182a09084918354a193814381a251903153a851a8)) = box17503_7_gram979_run8 := by decide +kernel

private def box17503_7_gram979_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram979_run8.bind (run row17503Orientation.signs 8 0x908490a24081a940841040989052a2859285954382a093a8a285a94182a09084))).map Grid.toRows)
private def box17503_7_gram979_run16 : Option (Grid 11) := box17503_7_gram979_run16Rows.map Grid.ofRows
private theorem box17503_7_gram979_run16_eq : (box17503_7_gram979_run8.bind (run row17503Orientation.signs 8 0x908490a24081a940841040989052a2859285954382a093a8a285a94182a09084)) = box17503_7_gram979_run16 := by decide +kernel

private def box17503_7_gram979_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram979_run16.bind (run row17503Orientation.signs 8 0x908490a24081a940841040989052a285))).map Grid.toRows)
private def box17503_7_gram979_run24 : Option (Grid 11) := box17503_7_gram979_run24Rows.map Grid.ofRows
private theorem box17503_7_gram979_run24_eq : (box17503_7_gram979_run16.bind (run row17503Orientation.signs 8 0x908490a24081a940841040989052a285)) = box17503_7_gram979_run24 := by decide +kernel

private theorem box17503_7_gram979_run : box17503_7_gram978_left.bind (run row17503Orientation.signs 32 0x908490a24081a940841040989052a2859285954382a093a8a285a94182a09084918354a193814381a251903153a851a850a8918484a140a1a3819381a0818031) = box17503_7_gram979_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x908490a24081a940841040989052a2859285954382a093a8a285a94182a09084918354a193814381a251903153a851a850a8918484a140a1a3819381a0818031 box17503_7_gram979_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x908490a24081a940841040989052a2859285954382a093a8a285a94182a09084918354a193814381a251903153a851a8 box17503_7_gram979_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x908490a24081a940841040989052a2859285954382a093a8a285a94182a09084 box17503_7_gram979_run16_eq (box17503_7_gram979_run24_eq)))

def box17503_7_gram979 : Tree 11 := .close 32 0x908490a24081a940841040989052a2859285954382a093a8a285a94182a09084918354a193814381a251903153a851a850a8918484a140a1a3819381a0818031
private theorem box17503_7_gram979_checked : box17503_7_gram979.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram978_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram979_run (by decide +kernel)

private def box17503_7_gram980_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram978_right.bind (run row17503Orientation.signs 8 0xa28582a093a8a285a94382a093a8a28582a0a28582a0a985954354a193814381a251a941215053a891a851a850a884a1a381a0818031))).map Grid.toRows)
private def box17503_7_gram980_run0 : Option (Grid 11) := box17503_7_gram980_run0Rows.map Grid.ofRows
private theorem box17503_7_gram980_run0_eq : (box17503_7_gram978_right.bind (run row17503Orientation.signs 8 0xa28582a093a8a285a94382a093a8a28582a0a28582a0a985954354a193814381a251a941215053a891a851a850a884a1a381a0818031)) = box17503_7_gram980_run0 := by decide +kernel

private def box17503_7_gram980_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram980_run0.bind (run row17503Orientation.signs 8 0xa28582a093a8a285a94382a093a8a28582a0a28582a0a985954354a193814381a251a9412150))).map Grid.toRows)
private def box17503_7_gram980_run8 : Option (Grid 11) := box17503_7_gram980_run8Rows.map Grid.ofRows
private theorem box17503_7_gram980_run8_eq : (box17503_7_gram980_run0.bind (run row17503Orientation.signs 8 0xa28582a093a8a285a94382a093a8a28582a0a28582a0a985954354a193814381a251a9412150)) = box17503_7_gram980_run8 := by decide +kernel

private def box17503_7_gram980_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram980_run8.bind (run row17503Orientation.signs 8 0xa28582a093a8a285a94382a093a8a28582a0a28582a0))).map Grid.toRows)
private def box17503_7_gram980_run16 : Option (Grid 11) := box17503_7_gram980_run16Rows.map Grid.ofRows
private theorem box17503_7_gram980_run16_eq : (box17503_7_gram980_run8.bind (run row17503Orientation.signs 8 0xa28582a093a8a285a94382a093a8a28582a0a28582a0)) = box17503_7_gram980_run16 := by decide +kernel

private def box17503_7_gram980_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram980_run16.bind (run row17503Orientation.signs 3 0xa28582a093a8))).map Grid.toRows)
private def box17503_7_gram980_run24 : Option (Grid 11) := box17503_7_gram980_run24Rows.map Grid.ofRows
private theorem box17503_7_gram980_run24_eq : (box17503_7_gram980_run16.bind (run row17503Orientation.signs 3 0xa28582a093a8)) = box17503_7_gram980_run24 := by decide +kernel

private theorem box17503_7_gram980_run : box17503_7_gram978_right.bind (run row17503Orientation.signs 27 0xa28582a093a8a285a94382a093a8a28582a0a28582a0a985954354a193814381a251a941215053a891a851a850a884a1a381a0818031) = box17503_7_gram980_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0xa28582a093a8a285a94382a093a8a28582a0a28582a0a985954354a193814381a251a941215053a891a851a850a884a1a381a0818031 box17503_7_gram980_run0_eq (run_from_eq row17503Orientation.signs 8 11 0xa28582a093a8a285a94382a093a8a28582a0a28582a0a985954354a193814381a251a9412150 box17503_7_gram980_run8_eq (run_from_eq row17503Orientation.signs 8 3 0xa28582a093a8a285a94382a093a8a28582a0a28582a0 box17503_7_gram980_run16_eq (box17503_7_gram980_run24_eq)))

private def box17503_7_gram980_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram980_run24 0 0 1 10 (115292786108718) false).map Grid.toRows)
private def box17503_7_gram980_left : Option (Grid 11) := box17503_7_gram980_leftRows.map Grid.ofRows
private theorem box17503_7_gram980_left_eq : splitChild? row17503Orientation.signs box17503_7_gram980_run24 0 0 1 10 (115292786108718) false = box17503_7_gram980_left := by decide +kernel

private def box17503_7_gram980_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram980_run24 0 0 1 10 (115292786108718) true).map Grid.toRows)
private def box17503_7_gram980_right : Option (Grid 11) := box17503_7_gram980_rightRows.map Grid.ofRows
private theorem box17503_7_gram980_right_eq : splitChild? row17503Orientation.signs box17503_7_gram980_run24 0 0 1 10 (115292786108718) true = box17503_7_gram980_right := by decide +kernel

private def box17503_7_gram981_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram980_left.bind (run row17503Orientation.signs 8 0x92769285954397a154a14381725182a021a093a853a851a89184a94375a184a1a381a081))).map Grid.toRows)
private def box17503_7_gram981_run0 : Option (Grid 11) := box17503_7_gram981_run0Rows.map Grid.ofRows
private theorem box17503_7_gram981_run0_eq : (box17503_7_gram980_left.bind (run row17503Orientation.signs 8 0x92769285954397a154a14381725182a021a093a853a851a89184a94375a184a1a381a081)) = box17503_7_gram981_run0 := by decide +kernel

private def box17503_7_gram981_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram981_run0.bind (run row17503Orientation.signs 8 0x92769285954397a154a14381725182a021a093a8))).map Grid.toRows)
private def box17503_7_gram981_run8 : Option (Grid 11) := box17503_7_gram981_run8Rows.map Grid.ofRows
private theorem box17503_7_gram981_run8_eq : (box17503_7_gram981_run0.bind (run row17503Orientation.signs 8 0x92769285954397a154a14381725182a021a093a8)) = box17503_7_gram981_run8 := by decide +kernel

private def box17503_7_gram981_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram981_run8.bind (run row17503Orientation.signs 2 0x92769285))).map Grid.toRows)
private def box17503_7_gram981_run16 : Option (Grid 11) := box17503_7_gram981_run16Rows.map Grid.ofRows
private theorem box17503_7_gram981_run16_eq : (box17503_7_gram981_run8.bind (run row17503Orientation.signs 2 0x92769285)) = box17503_7_gram981_run16 := by decide +kernel

private theorem box17503_7_gram981_run : box17503_7_gram980_left.bind (run row17503Orientation.signs 18 0x92769285954397a154a14381725182a021a093a853a851a89184a94375a184a1a381a081) = box17503_7_gram981_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x92769285954397a154a14381725182a021a093a853a851a89184a94375a184a1a381a081 box17503_7_gram981_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x92769285954397a154a14381725182a021a093a8 box17503_7_gram981_run8_eq (box17503_7_gram981_run16_eq))

def box17503_7_gram981 : Tree 11 := .close 18 0x92769285954397a154a14381725182a021a093a853a851a89184a94375a184a1a381a081
private theorem box17503_7_gram981_checked : box17503_7_gram981.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram980_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram981_run (by decide +kernel)

private def box17503_7_gram982_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram980_right.bind (run row17503Orientation.signs 8 0x934292a142a1a291a271a25142512130321032a921a993a842987296927682959285a943954397a154a14381a251725182a021a093a853a891a851a89184a94375a184a1a381a081))).map Grid.toRows)
private def box17503_7_gram982_run0 : Option (Grid 11) := box17503_7_gram982_run0Rows.map Grid.ofRows
private theorem box17503_7_gram982_run0_eq : (box17503_7_gram980_right.bind (run row17503Orientation.signs 8 0x934292a142a1a291a271a25142512130321032a921a993a842987296927682959285a943954397a154a14381a251725182a021a093a853a891a851a89184a94375a184a1a381a081)) = box17503_7_gram982_run0 := by decide +kernel

private def box17503_7_gram982_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram982_run0.bind (run row17503Orientation.signs 8 0x934292a142a1a291a271a25142512130321032a921a993a842987296927682959285a943954397a154a14381a251725182a021a093a853a8))).map Grid.toRows)
private def box17503_7_gram982_run8 : Option (Grid 11) := box17503_7_gram982_run8Rows.map Grid.ofRows
private theorem box17503_7_gram982_run8_eq : (box17503_7_gram982_run0.bind (run row17503Orientation.signs 8 0x934292a142a1a291a271a25142512130321032a921a993a842987296927682959285a943954397a154a14381a251725182a021a093a853a8)) = box17503_7_gram982_run8 := by decide +kernel

private def box17503_7_gram982_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram982_run8.bind (run row17503Orientation.signs 8 0x934292a142a1a291a271a25142512130321032a921a993a842987296927682959285a943954397a1))).map Grid.toRows)
private def box17503_7_gram982_run16 : Option (Grid 11) := box17503_7_gram982_run16Rows.map Grid.ofRows
private theorem box17503_7_gram982_run16_eq : (box17503_7_gram982_run8.bind (run row17503Orientation.signs 8 0x934292a142a1a291a271a25142512130321032a921a993a842987296927682959285a943954397a1)) = box17503_7_gram982_run16 := by decide +kernel

private def box17503_7_gram982_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram982_run16.bind (run row17503Orientation.signs 8 0x934292a142a1a291a271a25142512130321032a921a993a8))).map Grid.toRows)
private def box17503_7_gram982_run24 : Option (Grid 11) := box17503_7_gram982_run24Rows.map Grid.ofRows
private theorem box17503_7_gram982_run24_eq : (box17503_7_gram982_run16.bind (run row17503Orientation.signs 8 0x934292a142a1a291a271a25142512130321032a921a993a8)) = box17503_7_gram982_run24 := by decide +kernel

private def box17503_7_gram982_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram982_run24.bind (run row17503Orientation.signs 4 0x934292a142a1a291))).map Grid.toRows)
private def box17503_7_gram982_run32 : Option (Grid 11) := box17503_7_gram982_run32Rows.map Grid.ofRows
private theorem box17503_7_gram982_run32_eq : (box17503_7_gram982_run24.bind (run row17503Orientation.signs 4 0x934292a142a1a291)) = box17503_7_gram982_run32 := by decide +kernel

private theorem box17503_7_gram982_run : box17503_7_gram980_right.bind (run row17503Orientation.signs 36 0x934292a142a1a291a271a25142512130321032a921a993a842987296927682959285a943954397a154a14381a251725182a021a093a853a891a851a89184a94375a184a1a381a081) = box17503_7_gram982_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x934292a142a1a291a271a25142512130321032a921a993a842987296927682959285a943954397a154a14381a251725182a021a093a853a891a851a89184a94375a184a1a381a081 box17503_7_gram982_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x934292a142a1a291a271a25142512130321032a921a993a842987296927682959285a943954397a154a14381a251725182a021a093a853a8 box17503_7_gram982_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x934292a142a1a291a271a25142512130321032a921a993a842987296927682959285a943954397a1 box17503_7_gram982_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x934292a142a1a291a271a25142512130321032a921a993a8 box17503_7_gram982_run24_eq (box17503_7_gram982_run32_eq))))

def box17503_7_gram982 : Tree 11 := .close 36 0x934292a142a1a291a271a25142512130321032a921a993a842987296927682959285a943954397a154a14381a251725182a021a093a853a891a851a89184a94375a184a1a381a081
private theorem box17503_7_gram982_checked : box17503_7_gram982.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram980_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram982_run (by decide +kernel)

def box17503_7_gram980 : Tree 11 := .split 27 0xa28582a093a8a285a94382a093a8a28582a0a28582a0a985954354a193814381a251a941215053a891a851a850a884a1a381a0818031 1 10 (115292786108718) box17503_7_gram981 box17503_7_gram982
private theorem box17503_7_gram980_checked : box17503_7_gram980.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram978_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram980_run box17503_7_gram980_left_eq box17503_7_gram980_right_eq box17503_7_gram981_checked box17503_7_gram982_checked

def box17503_7_gram978 : Tree 11 := .split 2 0x91a891a4 1 8 (185376935159826) box17503_7_gram979 box17503_7_gram980
private theorem box17503_7_gram978_checked : box17503_7_gram978.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram974_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram978_run box17503_7_gram978_left_eq box17503_7_gram978_right_eq box17503_7_gram979_checked box17503_7_gram980_checked

def box17503_7_gram974 : Tree 11 := .split 0 0x0 1 10 (108957103927980) box17503_7_gram975 box17503_7_gram978
private theorem box17503_7_gram974_checked : box17503_7_gram974.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram973_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram974_run box17503_7_gram974_left_eq box17503_7_gram974_right_eq box17503_7_gram975_checked box17503_7_gram978_checked

private def box17503_7_gram983_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram973_right.bind (run row17503Orientation.signs 8 0x745187a575a154a175a851a887a3a381))).map Grid.toRows)
private def box17503_7_gram983_run0 : Option (Grid 11) := box17503_7_gram983_run0Rows.map Grid.ofRows
private theorem box17503_7_gram983_run0_eq : (box17503_7_gram973_right.bind (run row17503Orientation.signs 8 0x745187a575a154a175a851a887a3a381)) = box17503_7_gram983_run0 := by decide +kernel

private theorem box17503_7_gram983_run : box17503_7_gram973_right.bind (run row17503Orientation.signs 8 0x745187a575a154a175a851a887a3a381) = box17503_7_gram983_run0 :=
  box17503_7_gram983_run0_eq

private def box17503_7_gram983_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram983_run0 0 0 1 10 (108957103927980) false).map Grid.toRows)
private def box17503_7_gram983_left : Option (Grid 11) := box17503_7_gram983_leftRows.map Grid.ofRows
private theorem box17503_7_gram983_left_eq : splitChild? row17503Orientation.signs box17503_7_gram983_run0 0 0 1 10 (108957103927980) false = box17503_7_gram983_left := by decide +kernel

private def box17503_7_gram983_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram983_run0 0 0 1 10 (108957103927980) true).map Grid.toRows)
private def box17503_7_gram983_right : Option (Grid 11) := box17503_7_gram983_rightRows.map Grid.ofRows
private theorem box17503_7_gram983_right_eq : splitChild? row17503Orientation.signs box17503_7_gram983_run0 0 0 1 10 (108957103927980) true = box17503_7_gram983_right := by decide +kernel

private def box17503_7_gram984_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram983_left.bind (run row17503Orientation.signs 5 0x918374a1a25151a887a1))).map Grid.toRows)
private def box17503_7_gram984_run0 : Option (Grid 11) := box17503_7_gram984_run0Rows.map Grid.ofRows
private theorem box17503_7_gram984_run0_eq : (box17503_7_gram983_left.bind (run row17503Orientation.signs 5 0x918374a1a25151a887a1)) = box17503_7_gram984_run0 := by decide +kernel

private theorem box17503_7_gram984_run : box17503_7_gram983_left.bind (run row17503Orientation.signs 5 0x918374a1a25151a887a1) = box17503_7_gram984_run0 :=
  box17503_7_gram984_run0_eq

private def box17503_7_gram984_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram984_run0 0 0 1 8 (185376935159826) false).map Grid.toRows)
private def box17503_7_gram984_left : Option (Grid 11) := box17503_7_gram984_leftRows.map Grid.ofRows
private theorem box17503_7_gram984_left_eq : splitChild? row17503Orientation.signs box17503_7_gram984_run0 0 0 1 8 (185376935159826) false = box17503_7_gram984_left := by decide +kernel

private def box17503_7_gram984_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram984_run0 0 0 1 8 (185376935159826) true).map Grid.toRows)
private def box17503_7_gram984_right : Option (Grid 11) := box17503_7_gram984_rightRows.map Grid.ofRows
private theorem box17503_7_gram984_right_eq : splitChild? row17503Orientation.signs box17503_7_gram984_run0 0 0 1 8 (185376935159826) true = box17503_7_gram984_right := by decide +kernel

private def box17503_7_gram985_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram984_left.bind (run row17503Orientation.signs 8 0x512021a99276a28597817251a94182a0215075a871a851a850a8a0879184918387a184a19381a0818031))).map Grid.toRows)
private def box17503_7_gram985_run0 : Option (Grid 11) := box17503_7_gram985_run0Rows.map Grid.ofRows
private theorem box17503_7_gram985_run0_eq : (box17503_7_gram984_left.bind (run row17503Orientation.signs 8 0x512021a99276a28597817251a94182a0215075a871a851a850a8a0879184918387a184a19381a0818031)) = box17503_7_gram985_run0 := by decide +kernel

private def box17503_7_gram985_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram985_run0.bind (run row17503Orientation.signs 8 0x512021a99276a28597817251a94182a0215075a871a851a850a8))).map Grid.toRows)
private def box17503_7_gram985_run8 : Option (Grid 11) := box17503_7_gram985_run8Rows.map Grid.ofRows
private theorem box17503_7_gram985_run8_eq : (box17503_7_gram985_run0.bind (run row17503Orientation.signs 8 0x512021a99276a28597817251a94182a0215075a871a851a850a8)) = box17503_7_gram985_run8 := by decide +kernel

private def box17503_7_gram985_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram985_run8.bind (run row17503Orientation.signs 5 0x512021a99276a2859781))).map Grid.toRows)
private def box17503_7_gram985_run16 : Option (Grid 11) := box17503_7_gram985_run16Rows.map Grid.ofRows
private theorem box17503_7_gram985_run16_eq : (box17503_7_gram985_run8.bind (run row17503Orientation.signs 5 0x512021a99276a2859781)) = box17503_7_gram985_run16 := by decide +kernel

private theorem box17503_7_gram985_run : box17503_7_gram984_left.bind (run row17503Orientation.signs 21 0x512021a99276a28597817251a94182a0215075a871a851a850a8a0879184918387a184a19381a0818031) = box17503_7_gram985_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x512021a99276a28597817251a94182a0215075a871a851a850a8a0879184918387a184a19381a0818031 box17503_7_gram985_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x512021a99276a28597817251a94182a0215075a871a851a850a8 box17503_7_gram985_run8_eq (box17503_7_gram985_run16_eq))

def box17503_7_gram985 : Tree 11 := .close 21 0x512021a99276a28597817251a94182a0215075a871a851a850a8a0879184918387a184a19381a0818031
private theorem box17503_7_gram985_checked : box17503_7_gram985.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram984_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram985_run (by decide +kernel)

private def box17503_7_gram986_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram984_right.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285954397a1938172514251a94182a021a0a285918375a154a19381438182a053a851a89184918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_7_gram986_run0 : Option (Grid 11) := box17503_7_gram986_run0Rows.map Grid.ofRows
private theorem box17503_7_gram986_run0_eq : (box17503_7_gram984_right.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285954397a1938172514251a94182a021a0a285918375a154a19381438182a053a851a89184918384a1a3819381a0818031)) = box17503_7_gram986_run0 := by decide +kernel

private def box17503_7_gram986_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram986_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285954397a1938172514251a94182a021a0a285918375a154a19381438182a053a8))).map Grid.toRows)
private def box17503_7_gram986_run8 : Option (Grid 11) := box17503_7_gram986_run8Rows.map Grid.ofRows
private theorem box17503_7_gram986_run8_eq : (box17503_7_gram986_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285954397a1938172514251a94182a021a0a285918375a154a19381438182a053a8)) = box17503_7_gram986_run8 := by decide +kernel

private def box17503_7_gram986_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram986_run8.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285954397a1938172514251a94182a021a0))).map Grid.toRows)
private def box17503_7_gram986_run16 : Option (Grid 11) := box17503_7_gram986_run16Rows.map Grid.ofRows
private theorem box17503_7_gram986_run16_eq : (box17503_7_gram986_run8.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285954397a1938172514251a94182a021a0)) = box17503_7_gram986_run16 := by decide +kernel

private def box17503_7_gram986_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram986_run16.bind (run row17503Orientation.signs 7 0x429882a742a772969276a2859285))).map Grid.toRows)
private def box17503_7_gram986_run24 : Option (Grid 11) := box17503_7_gram986_run24Rows.map Grid.ofRows
private theorem box17503_7_gram986_run24_eq : (box17503_7_gram986_run16.bind (run row17503Orientation.signs 7 0x429882a742a772969276a2859285)) = box17503_7_gram986_run24 := by decide +kernel

private theorem box17503_7_gram986_run : box17503_7_gram984_right.bind (run row17503Orientation.signs 31 0x429882a742a772969276a2859285954397a1938172514251a94182a021a0a285918375a154a19381438182a053a851a89184918384a1a3819381a0818031) = box17503_7_gram986_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x429882a742a772969276a2859285954397a1938172514251a94182a021a0a285918375a154a19381438182a053a851a89184918384a1a3819381a0818031 box17503_7_gram986_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x429882a742a772969276a2859285954397a1938172514251a94182a021a0a285918375a154a19381438182a053a8 box17503_7_gram986_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x429882a742a772969276a2859285954397a1938172514251a94182a021a0 box17503_7_gram986_run16_eq (box17503_7_gram986_run24_eq)))

def box17503_7_gram986 : Tree 11 := .close 31 0x429882a742a772969276a2859285954397a1938172514251a94182a021a0a285918375a154a19381438182a053a851a89184918384a1a3819381a0818031
private theorem box17503_7_gram986_checked : box17503_7_gram986.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram984_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram986_run (by decide +kernel)

def box17503_7_gram984 : Tree 11 := .split 5 0x918374a1a25151a887a1 1 8 (185376935159826) box17503_7_gram985 box17503_7_gram986
private theorem box17503_7_gram984_checked : box17503_7_gram984.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram983_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram984_run box17503_7_gram984_left_eq box17503_7_gram984_right_eq box17503_7_gram985_checked box17503_7_gram986_checked

private def box17503_7_gram987_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram983_right.bind (run row17503Orientation.signs 4 0x9183a25151a891a4))).map Grid.toRows)
private def box17503_7_gram987_run0 : Option (Grid 11) := box17503_7_gram987_run0Rows.map Grid.ofRows
private theorem box17503_7_gram987_run0_eq : (box17503_7_gram983_right.bind (run row17503Orientation.signs 4 0x9183a25151a891a4)) = box17503_7_gram987_run0 := by decide +kernel

private theorem box17503_7_gram987_run : box17503_7_gram983_right.bind (run row17503Orientation.signs 4 0x9183a25151a891a4) = box17503_7_gram987_run0 :=
  box17503_7_gram987_run0_eq

private def box17503_7_gram987_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram987_run0 0 0 1 8 (185376935159826) false).map Grid.toRows)
private def box17503_7_gram987_left : Option (Grid 11) := box17503_7_gram987_leftRows.map Grid.ofRows
private theorem box17503_7_gram987_left_eq : splitChild? row17503Orientation.signs box17503_7_gram987_run0 0 0 1 8 (185376935159826) false = box17503_7_gram987_left := by decide +kernel

private def box17503_7_gram987_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram987_run0 0 0 1 8 (185376935159826) true).map Grid.toRows)
private def box17503_7_gram987_right : Option (Grid 11) := box17503_7_gram987_rightRows.map Grid.ofRows
private theorem box17503_7_gram987_right_eq : splitChild? row17503Orientation.signs box17503_7_gram987_run0 0 0 1 8 (185376935159826) true = box17503_7_gram987_right := by decide +kernel

private def box17503_7_gram988_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram987_left.bind (run row17503Orientation.signs 8 0x5421512021a9a298429882a721a772969276a2859285954397a197817251a94182a093a8918375a154a193814381a251a941215053a851a850a89184918387a184a1a3819381a0818031))).map Grid.toRows)
private def box17503_7_gram988_run0 : Option (Grid 11) := box17503_7_gram988_run0Rows.map Grid.ofRows
private theorem box17503_7_gram988_run0_eq : (box17503_7_gram987_left.bind (run row17503Orientation.signs 8 0x5421512021a9a298429882a721a772969276a2859285954397a197817251a94182a093a8918375a154a193814381a251a941215053a851a850a89184918387a184a1a3819381a0818031)) = box17503_7_gram988_run0 := by decide +kernel

private def box17503_7_gram988_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram988_run0.bind (run row17503Orientation.signs 8 0x5421512021a9a298429882a721a772969276a2859285954397a197817251a94182a093a8918375a154a193814381a251a941215053a851a850a8))).map Grid.toRows)
private def box17503_7_gram988_run8 : Option (Grid 11) := box17503_7_gram988_run8Rows.map Grid.ofRows
private theorem box17503_7_gram988_run8_eq : (box17503_7_gram988_run0.bind (run row17503Orientation.signs 8 0x5421512021a9a298429882a721a772969276a2859285954397a197817251a94182a093a8918375a154a193814381a251a941215053a851a850a8)) = box17503_7_gram988_run8 := by decide +kernel

private def box17503_7_gram988_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram988_run8.bind (run row17503Orientation.signs 8 0x5421512021a9a298429882a721a772969276a2859285954397a197817251a94182a093a8918375a154a1))).map Grid.toRows)
private def box17503_7_gram988_run16 : Option (Grid 11) := box17503_7_gram988_run16Rows.map Grid.ofRows
private theorem box17503_7_gram988_run16_eq : (box17503_7_gram988_run8.bind (run row17503Orientation.signs 8 0x5421512021a9a298429882a721a772969276a2859285954397a197817251a94182a093a8918375a154a1)) = box17503_7_gram988_run16 := by decide +kernel

private def box17503_7_gram988_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram988_run16.bind (run row17503Orientation.signs 8 0x5421512021a9a298429882a721a772969276a2859285954397a1))).map Grid.toRows)
private def box17503_7_gram988_run24 : Option (Grid 11) := box17503_7_gram988_run24Rows.map Grid.ofRows
private theorem box17503_7_gram988_run24_eq : (box17503_7_gram988_run16.bind (run row17503Orientation.signs 8 0x5421512021a9a298429882a721a772969276a2859285954397a1)) = box17503_7_gram988_run24 := by decide +kernel

private def box17503_7_gram988_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram988_run24.bind (run row17503Orientation.signs 5 0x5421512021a9a2984298))).map Grid.toRows)
private def box17503_7_gram988_run32 : Option (Grid 11) := box17503_7_gram988_run32Rows.map Grid.ofRows
private theorem box17503_7_gram988_run32_eq : (box17503_7_gram988_run24.bind (run row17503Orientation.signs 5 0x5421512021a9a2984298)) = box17503_7_gram988_run32 := by decide +kernel

private theorem box17503_7_gram988_run : box17503_7_gram987_left.bind (run row17503Orientation.signs 37 0x5421512021a9a298429882a721a772969276a2859285954397a197817251a94182a093a8918375a154a193814381a251a941215053a851a850a89184918387a184a1a3819381a0818031) = box17503_7_gram988_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x5421512021a9a298429882a721a772969276a2859285954397a197817251a94182a093a8918375a154a193814381a251a941215053a851a850a89184918387a184a1a3819381a0818031 box17503_7_gram988_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x5421512021a9a298429882a721a772969276a2859285954397a197817251a94182a093a8918375a154a193814381a251a941215053a851a850a8 box17503_7_gram988_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x5421512021a9a298429882a721a772969276a2859285954397a197817251a94182a093a8918375a154a1 box17503_7_gram988_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x5421512021a9a298429882a721a772969276a2859285954397a1 box17503_7_gram988_run24_eq (box17503_7_gram988_run32_eq))))

def box17503_7_gram988 : Tree 11 := .close 37 0x5421512021a9a298429882a721a772969276a2859285954397a197817251a94182a093a8918375a154a193814381a251a941215053a851a850a89184918387a184a1a3819381a0818031
private theorem box17503_7_gram988_checked : box17503_7_gram988.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram987_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram988_run (by decide +kernel)

private def box17503_7_gram989_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram987_right.bind (run row17503Orientation.signs 8 0x904390a2a092905240a1a271a041a980a940431093a8409821a772969276a28592859043905297a17251a94182a021a095a893a89276a28592859183954397a17251a94182a021a093a8a2859183a94182a093a8a285918375a154a190a193814381a94182a053a891a851a850a890a4918484a140a1a381a0818031))).map Grid.toRows)
private def box17503_7_gram989_run0 : Option (Grid 11) := box17503_7_gram989_run0Rows.map Grid.ofRows
private theorem box17503_7_gram989_run0_eq : (box17503_7_gram987_right.bind (run row17503Orientation.signs 8 0x904390a2a092905240a1a271a041a980a940431093a8409821a772969276a28592859043905297a17251a94182a021a095a893a89276a28592859183954397a17251a94182a021a093a8a2859183a94182a093a8a285918375a154a190a193814381a94182a053a891a851a850a890a4918484a140a1a381a0818031)) = box17503_7_gram989_run0 := by decide +kernel

private def box17503_7_gram989_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram989_run0.bind (run row17503Orientation.signs 8 0x904390a2a092905240a1a271a041a980a940431093a8409821a772969276a28592859043905297a17251a94182a021a095a893a89276a28592859183954397a17251a94182a021a093a8a2859183a94182a093a8a285918375a154a190a193814381a94182a053a891a851a8))).map Grid.toRows)
private def box17503_7_gram989_run8 : Option (Grid 11) := box17503_7_gram989_run8Rows.map Grid.ofRows
private theorem box17503_7_gram989_run8_eq : (box17503_7_gram989_run0.bind (run row17503Orientation.signs 8 0x904390a2a092905240a1a271a041a980a940431093a8409821a772969276a28592859043905297a17251a94182a021a095a893a89276a28592859183954397a17251a94182a021a093a8a2859183a94182a093a8a285918375a154a190a193814381a94182a053a891a851a8)) = box17503_7_gram989_run8 := by decide +kernel

private def box17503_7_gram989_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram989_run8.bind (run row17503Orientation.signs 8 0x904390a2a092905240a1a271a041a980a940431093a8409821a772969276a28592859043905297a17251a94182a021a095a893a89276a28592859183954397a17251a94182a021a093a8a2859183a94182a093a8a285918375a154a1))).map Grid.toRows)
private def box17503_7_gram989_run16 : Option (Grid 11) := box17503_7_gram989_run16Rows.map Grid.ofRows
private theorem box17503_7_gram989_run16_eq : (box17503_7_gram989_run8.bind (run row17503Orientation.signs 8 0x904390a2a092905240a1a271a041a980a940431093a8409821a772969276a28592859043905297a17251a94182a021a095a893a89276a28592859183954397a17251a94182a021a093a8a2859183a94182a093a8a285918375a154a1)) = box17503_7_gram989_run16 := by decide +kernel

private def box17503_7_gram989_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram989_run16.bind (run row17503Orientation.signs 8 0x904390a2a092905240a1a271a041a980a940431093a8409821a772969276a28592859043905297a17251a94182a021a095a893a89276a28592859183954397a17251a94182a021a093a8a285))).map Grid.toRows)
private def box17503_7_gram989_run24 : Option (Grid 11) := box17503_7_gram989_run24Rows.map Grid.ofRows
private theorem box17503_7_gram989_run24_eq : (box17503_7_gram989_run16.bind (run row17503Orientation.signs 8 0x904390a2a092905240a1a271a041a980a940431093a8409821a772969276a28592859043905297a17251a94182a021a095a893a89276a28592859183954397a17251a94182a021a093a8a285)) = box17503_7_gram989_run24 := by decide +kernel

private def box17503_7_gram989_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram989_run24.bind (run row17503Orientation.signs 8 0x904390a2a092905240a1a271a041a980a940431093a8409821a772969276a28592859043905297a17251a94182a021a095a893a89276a28592859183))).map Grid.toRows)
private def box17503_7_gram989_run32 : Option (Grid 11) := box17503_7_gram989_run32Rows.map Grid.ofRows
private theorem box17503_7_gram989_run32_eq : (box17503_7_gram989_run24.bind (run row17503Orientation.signs 8 0x904390a2a092905240a1a271a041a980a940431093a8409821a772969276a28592859043905297a17251a94182a021a095a893a89276a28592859183)) = box17503_7_gram989_run32 := by decide +kernel

private def box17503_7_gram989_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram989_run32.bind (run row17503Orientation.signs 8 0x904390a2a092905240a1a271a041a980a940431093a8409821a772969276a28592859043905297a17251a941))).map Grid.toRows)
private def box17503_7_gram989_run40 : Option (Grid 11) := box17503_7_gram989_run40Rows.map Grid.ofRows
private theorem box17503_7_gram989_run40_eq : (box17503_7_gram989_run32.bind (run row17503Orientation.signs 8 0x904390a2a092905240a1a271a041a980a940431093a8409821a772969276a28592859043905297a17251a941)) = box17503_7_gram989_run40 := by decide +kernel

private def box17503_7_gram989_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram989_run40.bind (run row17503Orientation.signs 8 0x904390a2a092905240a1a271a041a980a940431093a8409821a77296))).map Grid.toRows)
private def box17503_7_gram989_run48 : Option (Grid 11) := box17503_7_gram989_run48Rows.map Grid.ofRows
private theorem box17503_7_gram989_run48_eq : (box17503_7_gram989_run40.bind (run row17503Orientation.signs 8 0x904390a2a092905240a1a271a041a980a940431093a8409821a77296)) = box17503_7_gram989_run48 := by decide +kernel

private def box17503_7_gram989_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram989_run48.bind (run row17503Orientation.signs 6 0x904390a2a092905240a1a271))).map Grid.toRows)
private def box17503_7_gram989_run56 : Option (Grid 11) := box17503_7_gram989_run56Rows.map Grid.ofRows
private theorem box17503_7_gram989_run56_eq : (box17503_7_gram989_run48.bind (run row17503Orientation.signs 6 0x904390a2a092905240a1a271)) = box17503_7_gram989_run56 := by decide +kernel

private theorem box17503_7_gram989_run : box17503_7_gram987_right.bind (run row17503Orientation.signs 62 0x904390a2a092905240a1a271a041a980a940431093a8409821a772969276a28592859043905297a17251a94182a021a095a893a89276a28592859183954397a17251a94182a021a093a8a2859183a94182a093a8a285918375a154a190a193814381a94182a053a891a851a850a890a4918484a140a1a381a0818031) = box17503_7_gram989_run56 :=
  run_from_eq row17503Orientation.signs 8 54 0x904390a2a092905240a1a271a041a980a940431093a8409821a772969276a28592859043905297a17251a94182a021a095a893a89276a28592859183954397a17251a94182a021a093a8a2859183a94182a093a8a285918375a154a190a193814381a94182a053a891a851a850a890a4918484a140a1a381a0818031 box17503_7_gram989_run0_eq (run_from_eq row17503Orientation.signs 8 46 0x904390a2a092905240a1a271a041a980a940431093a8409821a772969276a28592859043905297a17251a94182a021a095a893a89276a28592859183954397a17251a94182a021a093a8a2859183a94182a093a8a285918375a154a190a193814381a94182a053a891a851a8 box17503_7_gram989_run8_eq (run_from_eq row17503Orientation.signs 8 38 0x904390a2a092905240a1a271a041a980a940431093a8409821a772969276a28592859043905297a17251a94182a021a095a893a89276a28592859183954397a17251a94182a021a093a8a2859183a94182a093a8a285918375a154a1 box17503_7_gram989_run16_eq (run_from_eq row17503Orientation.signs 8 30 0x904390a2a092905240a1a271a041a980a940431093a8409821a772969276a28592859043905297a17251a94182a021a095a893a89276a28592859183954397a17251a94182a021a093a8a285 box17503_7_gram989_run24_eq (run_from_eq row17503Orientation.signs 8 22 0x904390a2a092905240a1a271a041a980a940431093a8409821a772969276a28592859043905297a17251a94182a021a095a893a89276a28592859183 box17503_7_gram989_run32_eq (run_from_eq row17503Orientation.signs 8 14 0x904390a2a092905240a1a271a041a980a940431093a8409821a772969276a28592859043905297a17251a941 box17503_7_gram989_run40_eq (run_from_eq row17503Orientation.signs 8 6 0x904390a2a092905240a1a271a041a980a940431093a8409821a77296 box17503_7_gram989_run48_eq (box17503_7_gram989_run56_eq)))))))

def box17503_7_gram989 : Tree 11 := .close 62 0x904390a2a092905240a1a271a041a980a940431093a8409821a772969276a28592859043905297a17251a94182a021a095a893a89276a28592859183954397a17251a94182a021a093a8a2859183a94182a093a8a285918375a154a190a193814381a94182a053a891a851a850a890a4918484a140a1a381a0818031
private theorem box17503_7_gram989_checked : box17503_7_gram989.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram987_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram989_run (by decide +kernel)

def box17503_7_gram987 : Tree 11 := .split 4 0x9183a25151a891a4 1 8 (185376935159826) box17503_7_gram988 box17503_7_gram989
private theorem box17503_7_gram987_checked : box17503_7_gram987.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram983_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram987_run box17503_7_gram987_left_eq box17503_7_gram987_right_eq box17503_7_gram988_checked box17503_7_gram989_checked

def box17503_7_gram983 : Tree 11 := .split 8 0x745187a575a154a175a851a887a3a381 1 10 (108957103927980) box17503_7_gram984 box17503_7_gram987
private theorem box17503_7_gram983_checked : box17503_7_gram983.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram973_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram983_run box17503_7_gram983_left_eq box17503_7_gram983_right_eq box17503_7_gram984_checked box17503_7_gram987_checked

def box17503_7_gram973 : Tree 11 := .split 1 0x8431 8 10 (-58271646482077) box17503_7_gram974 box17503_7_gram983
private theorem box17503_7_gram973_checked : box17503_7_gram973.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram963_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram973_run box17503_7_gram973_left_eq box17503_7_gram973_right_eq box17503_7_gram974_checked box17503_7_gram983_checked

def box17503_7_gram963 : Tree 11 := .split 0 0x0 1 8 (173097215861337) box17503_7_gram964 box17503_7_gram973
theorem box17503_7_gram963_checked : box17503_7_gram963.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram929_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram963_run box17503_7_gram963_left_eq box17503_7_gram963_right_eq box17503_7_gram964_checked box17503_7_gram973_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
