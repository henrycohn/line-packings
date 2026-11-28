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
private theorem box17503_4_gram830_run : box17503_4_gram804_right.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram804_right :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram804_right

private def box17503_4_gram830_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram804_right 0 0 1 8 (171556306646228) false).map Grid.toRows)
private def box17503_4_gram830_left : Option (Grid 11) := box17503_4_gram830_leftRows.map Grid.ofRows
private theorem box17503_4_gram830_left_eq : splitChild? row17503Orientation.signs box17503_4_gram804_right 0 0 1 8 (171556306646228) false = box17503_4_gram830_left := by decide +kernel

private def box17503_4_gram830_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram804_right 0 0 1 8 (171556306646228) true).map Grid.toRows)
private def box17503_4_gram830_right : Option (Grid 11) := box17503_4_gram830_rightRows.map Grid.ofRows
private theorem box17503_4_gram830_right_eq : splitChild? row17503Orientation.signs box17503_4_gram804_right 0 0 1 8 (171556306646228) true = box17503_4_gram830_right := by decide +kernel

private def box17503_4_gram831_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram830_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_4_gram831_run0 : Option (Grid 11) := box17503_4_gram831_run0Rows.map Grid.ofRows
private theorem box17503_4_gram831_run0_eq : (box17503_4_gram830_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_4_gram831_run0 := by decide +kernel

private theorem box17503_4_gram831_run : box17503_4_gram830_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_4_gram831_run0 :=
  box17503_4_gram831_run0_eq

private def box17503_4_gram831_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram831_run0 0 0 1 10 (132287420100097) false).map Grid.toRows)
private def box17503_4_gram831_left : Option (Grid 11) := box17503_4_gram831_leftRows.map Grid.ofRows
private theorem box17503_4_gram831_left_eq : splitChild? row17503Orientation.signs box17503_4_gram831_run0 0 0 1 10 (132287420100097) false = box17503_4_gram831_left := by decide +kernel

private def box17503_4_gram831_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram831_run0 0 0 1 10 (132287420100097) true).map Grid.toRows)
private def box17503_4_gram831_right : Option (Grid 11) := box17503_4_gram831_rightRows.map Grid.ofRows
private theorem box17503_4_gram831_right_eq : splitChild? row17503Orientation.signs box17503_4_gram831_run0 0 0 1 10 (132287420100097) true = box17503_4_gram831_right := by decide +kernel

private def box17503_4_gram832_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram831_left.bind (run row17503Orientation.signs 8 0x54a14381a08151a8a08384a1a381a371))).map Grid.toRows)
private def box17503_4_gram832_run0 : Option (Grid 11) := box17503_4_gram832_run0Rows.map Grid.ofRows
private theorem box17503_4_gram832_run0_eq : (box17503_4_gram831_left.bind (run row17503Orientation.signs 8 0x54a14381a08151a8a08384a1a381a371)) = box17503_4_gram832_run0 := by decide +kernel

private theorem box17503_4_gram832_run : box17503_4_gram831_left.bind (run row17503Orientation.signs 8 0x54a14381a08151a8a08384a1a381a371) = box17503_4_gram832_run0 :=
  box17503_4_gram832_run0_eq

private def box17503_4_gram832_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram832_run0 0 0 8 10 (-55391853107821) false).map Grid.toRows)
private def box17503_4_gram832_left : Option (Grid 11) := box17503_4_gram832_leftRows.map Grid.ofRows
private theorem box17503_4_gram832_left_eq : splitChild? row17503Orientation.signs box17503_4_gram832_run0 0 0 8 10 (-55391853107821) false = box17503_4_gram832_left := by decide +kernel

private def box17503_4_gram832_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram832_run0 0 0 8 10 (-55391853107821) true).map Grid.toRows)
private def box17503_4_gram832_right : Option (Grid 11) := box17503_4_gram832_rightRows.map Grid.ofRows
private theorem box17503_4_gram832_right_eq : splitChild? row17503Orientation.signs box17503_4_gram832_run0 0 0 8 10 (-55391853107821) true = box17503_4_gram832_right := by decide +kernel

private def box17503_4_gram833_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram832_left.bind (run row17503Orientation.signs 8 0x72a1903121a0a28582a0a285918382a0a28571a487a19381745182a087a5918375a154a19381a25175a853a851a8918487a384a1))).map Grid.toRows)
private def box17503_4_gram833_run0 : Option (Grid 11) := box17503_4_gram833_run0Rows.map Grid.ofRows
private theorem box17503_4_gram833_run0_eq : (box17503_4_gram832_left.bind (run row17503Orientation.signs 8 0x72a1903121a0a28582a0a285918382a0a28571a487a19381745182a087a5918375a154a19381a25175a853a851a8918487a384a1)) = box17503_4_gram833_run0 := by decide +kernel

private def box17503_4_gram833_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram833_run0.bind (run row17503Orientation.signs 8 0x72a1903121a0a28582a0a285918382a0a28571a487a19381745182a087a5918375a154a1))).map Grid.toRows)
private def box17503_4_gram833_run8 : Option (Grid 11) := box17503_4_gram833_run8Rows.map Grid.ofRows
private theorem box17503_4_gram833_run8_eq : (box17503_4_gram833_run0.bind (run row17503Orientation.signs 8 0x72a1903121a0a28582a0a285918382a0a28571a487a19381745182a087a5918375a154a1)) = box17503_4_gram833_run8 := by decide +kernel

private def box17503_4_gram833_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram833_run8.bind (run row17503Orientation.signs 8 0x72a1903121a0a28582a0a285918382a0a28571a4))).map Grid.toRows)
private def box17503_4_gram833_run16 : Option (Grid 11) := box17503_4_gram833_run16Rows.map Grid.ofRows
private theorem box17503_4_gram833_run16_eq : (box17503_4_gram833_run8.bind (run row17503Orientation.signs 8 0x72a1903121a0a28582a0a285918382a0a28571a4)) = box17503_4_gram833_run16 := by decide +kernel

private def box17503_4_gram833_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram833_run16.bind (run row17503Orientation.signs 2 0x72a19031))).map Grid.toRows)
private def box17503_4_gram833_run24 : Option (Grid 11) := box17503_4_gram833_run24Rows.map Grid.ofRows
private theorem box17503_4_gram833_run24_eq : (box17503_4_gram833_run16.bind (run row17503Orientation.signs 2 0x72a19031)) = box17503_4_gram833_run24 := by decide +kernel

private theorem box17503_4_gram833_run : box17503_4_gram832_left.bind (run row17503Orientation.signs 26 0x72a1903121a0a28582a0a285918382a0a28571a487a19381745182a087a5918375a154a19381a25175a853a851a8918487a384a1) = box17503_4_gram833_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x72a1903121a0a28582a0a285918382a0a28571a487a19381745182a087a5918375a154a19381a25175a853a851a8918487a384a1 box17503_4_gram833_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x72a1903121a0a28582a0a285918382a0a28571a487a19381745182a087a5918375a154a1 box17503_4_gram833_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x72a1903121a0a28582a0a285918382a0a28571a4 box17503_4_gram833_run16_eq (box17503_4_gram833_run24_eq)))

private def box17503_4_gram833_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram833_run24 0 0 1 8 (159150930339178) false).map Grid.toRows)
private def box17503_4_gram833_left : Option (Grid 11) := box17503_4_gram833_leftRows.map Grid.ofRows
private theorem box17503_4_gram833_left_eq : splitChild? row17503Orientation.signs box17503_4_gram833_run24 0 0 1 8 (159150930339178) false = box17503_4_gram833_left := by decide +kernel

private def box17503_4_gram833_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram833_run24 0 0 1 8 (159150930339178) true).map Grid.toRows)
private def box17503_4_gram833_right : Option (Grid 11) := box17503_4_gram833_rightRows.map Grid.ofRows
private theorem box17503_4_gram833_right_eq : splitChild? row17503Orientation.signs box17503_4_gram833_run24 0 0 1 8 (159150930339178) true = box17503_4_gram833_right := by decide +kernel

private def box17503_4_gram834_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram833_left.bind (run row17503Orientation.signs 8 0x905292a1a981a92121a050a8927691849084954384a197819381a08140818031))).map Grid.toRows)
private def box17503_4_gram834_run0 : Option (Grid 11) := box17503_4_gram834_run0Rows.map Grid.ofRows
private theorem box17503_4_gram834_run0_eq : (box17503_4_gram833_left.bind (run row17503Orientation.signs 8 0x905292a1a981a92121a050a8927691849084954384a197819381a08140818031)) = box17503_4_gram834_run0 := by decide +kernel

private def box17503_4_gram834_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram834_run0.bind (run row17503Orientation.signs 8 0x905292a1a981a92121a050a892769184))).map Grid.toRows)
private def box17503_4_gram834_run8 : Option (Grid 11) := box17503_4_gram834_run8Rows.map Grid.ofRows
private theorem box17503_4_gram834_run8_eq : (box17503_4_gram834_run0.bind (run row17503Orientation.signs 8 0x905292a1a981a92121a050a892769184)) = box17503_4_gram834_run8 := by decide +kernel

private theorem box17503_4_gram834_run : box17503_4_gram833_left.bind (run row17503Orientation.signs 16 0x905292a1a981a92121a050a8927691849084954384a197819381a08140818031) = box17503_4_gram834_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x905292a1a981a92121a050a8927691849084954384a197819381a08140818031 box17503_4_gram834_run0_eq (box17503_4_gram834_run8_eq)

def box17503_4_gram834 : Tree 11 := .close 16 0x905292a1a981a92121a050a8927691849084954384a197819381a08140818031
private theorem box17503_4_gram834_checked : box17503_4_gram834.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram833_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram834_run (by decide +kernel)

private def box17503_4_gram835_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram833_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976254a192a1978193817251a94182a021a051a87296928591849183954384a193814381a0818031))).map Grid.toRows)
private def box17503_4_gram835_run0 : Option (Grid 11) := box17503_4_gram835_run0Rows.map Grid.ofRows
private theorem box17503_4_gram835_run0_eq : (box17503_4_gram833_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976254a192a1978193817251a94182a021a051a87296928591849183954384a193814381a0818031)) = box17503_4_gram835_run0 := by decide +kernel

private def box17503_4_gram835_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram835_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976254a192a1978193817251a94182a021a051a872969285))).map Grid.toRows)
private def box17503_4_gram835_run8 : Option (Grid 11) := box17503_4_gram835_run8Rows.map Grid.ofRows
private theorem box17503_4_gram835_run8_eq : (box17503_4_gram835_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976254a192a1978193817251a94182a021a051a872969285)) = box17503_4_gram835_run8 := by decide +kernel

private def box17503_4_gram835_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram835_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976254a192a19781))).map Grid.toRows)
private def box17503_4_gram835_run16 : Option (Grid 11) := box17503_4_gram835_run16Rows.map Grid.ofRows
private theorem box17503_4_gram835_run16_eq : (box17503_4_gram835_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976254a192a19781)) = box17503_4_gram835_run16 := by decide +kernel

private def box17503_4_gram835_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram835_run16.bind (run row17503Orientation.signs 3 0x21a721977296))).map Grid.toRows)
private def box17503_4_gram835_run24 : Option (Grid 11) := box17503_4_gram835_run24Rows.map Grid.ofRows
private theorem box17503_4_gram835_run24_eq : (box17503_4_gram835_run16.bind (run row17503Orientation.signs 3 0x21a721977296)) = box17503_4_gram835_run24 := by decide +kernel

private theorem box17503_4_gram835_run : box17503_4_gram833_right.bind (run row17503Orientation.signs 27 0x21a7219772969276a28592859543976254a192a1978193817251a94182a021a051a87296928591849183954384a193814381a0818031) = box17503_4_gram835_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x21a7219772969276a28592859543976254a192a1978193817251a94182a021a051a87296928591849183954384a193814381a0818031 box17503_4_gram835_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x21a7219772969276a28592859543976254a192a1978193817251a94182a021a051a872969285 box17503_4_gram835_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x21a7219772969276a28592859543976254a192a19781 box17503_4_gram835_run16_eq (box17503_4_gram835_run24_eq)))

def box17503_4_gram835 : Tree 11 := .close 27 0x21a7219772969276a28592859543976254a192a1978193817251a94182a021a051a87296928591849183954384a193814381a0818031
private theorem box17503_4_gram835_checked : box17503_4_gram835.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram833_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram835_run (by decide +kernel)

def box17503_4_gram833 : Tree 11 := .split 26 0x72a1903121a0a28582a0a285918382a0a28571a487a19381745182a087a5918375a154a19381a25175a853a851a8918487a384a1 1 8 (159150930339178) box17503_4_gram834 box17503_4_gram835
private theorem box17503_4_gram833_checked : box17503_4_gram833.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram832_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram833_run box17503_4_gram833_left_eq box17503_4_gram833_right_eq box17503_4_gram834_checked box17503_4_gram835_checked

private def box17503_4_gram836_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram832_right.bind (run row17503Orientation.signs 8 0x9276928597a4829495439243a98242a19381725182a021a0324042989276a28592857285918395439781938182a0a28582a075a8a08771a4918387a175a174a154a193817451a251425175a853a851a8918487a384a140a1a381a081))).map Grid.toRows)
private def box17503_4_gram836_run0 : Option (Grid 11) := box17503_4_gram836_run0Rows.map Grid.ofRows
private theorem box17503_4_gram836_run0_eq : (box17503_4_gram832_right.bind (run row17503Orientation.signs 8 0x9276928597a4829495439243a98242a19381725182a021a0324042989276a28592857285918395439781938182a0a28582a075a8a08771a4918387a175a174a154a193817451a251425175a853a851a8918487a384a140a1a381a081)) = box17503_4_gram836_run0 := by decide +kernel

private def box17503_4_gram836_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram836_run0.bind (run row17503Orientation.signs 8 0x9276928597a4829495439243a98242a19381725182a021a0324042989276a28592857285918395439781938182a0a28582a075a8a08771a4918387a175a174a154a193817451a251425175a8))).map Grid.toRows)
private def box17503_4_gram836_run8 : Option (Grid 11) := box17503_4_gram836_run8Rows.map Grid.ofRows
private theorem box17503_4_gram836_run8_eq : (box17503_4_gram836_run0.bind (run row17503Orientation.signs 8 0x9276928597a4829495439243a98242a19381725182a021a0324042989276a28592857285918395439781938182a0a28582a075a8a08771a4918387a175a174a154a193817451a251425175a8)) = box17503_4_gram836_run8 := by decide +kernel

private def box17503_4_gram836_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram836_run8.bind (run row17503Orientation.signs 8 0x9276928597a4829495439243a98242a19381725182a021a0324042989276a28592857285918395439781938182a0a28582a075a8a08771a4918387a1))).map Grid.toRows)
private def box17503_4_gram836_run16 : Option (Grid 11) := box17503_4_gram836_run16Rows.map Grid.ofRows
private theorem box17503_4_gram836_run16_eq : (box17503_4_gram836_run8.bind (run row17503Orientation.signs 8 0x9276928597a4829495439243a98242a19381725182a021a0324042989276a28592857285918395439781938182a0a28582a075a8a08771a4918387a1)) = box17503_4_gram836_run16 := by decide +kernel

private def box17503_4_gram836_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram836_run16.bind (run row17503Orientation.signs 8 0x9276928597a4829495439243a98242a19381725182a021a0324042989276a285928572859183954397819381))).map Grid.toRows)
private def box17503_4_gram836_run24 : Option (Grid 11) := box17503_4_gram836_run24Rows.map Grid.ofRows
private theorem box17503_4_gram836_run24_eq : (box17503_4_gram836_run16.bind (run row17503Orientation.signs 8 0x9276928597a4829495439243a98242a19381725182a021a0324042989276a285928572859183954397819381)) = box17503_4_gram836_run24 := by decide +kernel

private def box17503_4_gram836_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram836_run24.bind (run row17503Orientation.signs 8 0x9276928597a4829495439243a98242a19381725182a021a032404298))).map Grid.toRows)
private def box17503_4_gram836_run32 : Option (Grid 11) := box17503_4_gram836_run32Rows.map Grid.ofRows
private theorem box17503_4_gram836_run32_eq : (box17503_4_gram836_run24.bind (run row17503Orientation.signs 8 0x9276928597a4829495439243a98242a19381725182a021a032404298)) = box17503_4_gram836_run32 := by decide +kernel

private def box17503_4_gram836_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram836_run32.bind (run row17503Orientation.signs 6 0x9276928597a4829495439243))).map Grid.toRows)
private def box17503_4_gram836_run40 : Option (Grid 11) := box17503_4_gram836_run40Rows.map Grid.ofRows
private theorem box17503_4_gram836_run40_eq : (box17503_4_gram836_run32.bind (run row17503Orientation.signs 6 0x9276928597a4829495439243)) = box17503_4_gram836_run40 := by decide +kernel

private theorem box17503_4_gram836_run : box17503_4_gram832_right.bind (run row17503Orientation.signs 46 0x9276928597a4829495439243a98242a19381725182a021a0324042989276a28592857285918395439781938182a0a28582a075a8a08771a4918387a175a174a154a193817451a251425175a853a851a8918487a384a140a1a381a081) = box17503_4_gram836_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x9276928597a4829495439243a98242a19381725182a021a0324042989276a28592857285918395439781938182a0a28582a075a8a08771a4918387a175a174a154a193817451a251425175a853a851a8918487a384a140a1a381a081 box17503_4_gram836_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x9276928597a4829495439243a98242a19381725182a021a0324042989276a28592857285918395439781938182a0a28582a075a8a08771a4918387a175a174a154a193817451a251425175a8 box17503_4_gram836_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x9276928597a4829495439243a98242a19381725182a021a0324042989276a28592857285918395439781938182a0a28582a075a8a08771a4918387a1 box17503_4_gram836_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x9276928597a4829495439243a98242a19381725182a021a0324042989276a285928572859183954397819381 box17503_4_gram836_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x9276928597a4829495439243a98242a19381725182a021a032404298 box17503_4_gram836_run32_eq (box17503_4_gram836_run40_eq)))))

def box17503_4_gram836 : Tree 11 := .close 46 0x9276928597a4829495439243a98242a19381725182a021a0324042989276a28592857285918395439781938182a0a28582a075a8a08771a4918387a175a174a154a193817451a251425175a853a851a8918487a384a140a1a381a081
private theorem box17503_4_gram836_checked : box17503_4_gram836.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram832_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram836_run (by decide +kernel)

def box17503_4_gram832 : Tree 11 := .split 8 0x54a14381a08151a8a08384a1a381a371 8 10 (-55391853107821) box17503_4_gram833 box17503_4_gram836
private theorem box17503_4_gram832_checked : box17503_4_gram832.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram831_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram832_run box17503_4_gram832_left_eq box17503_4_gram832_right_eq box17503_4_gram833_checked box17503_4_gram836_checked

private def box17503_4_gram837_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram831_right.bind (run row17503Orientation.signs 8 0x903191839381918391a4a083a381a041))).map Grid.toRows)
private def box17503_4_gram837_run0 : Option (Grid 11) := box17503_4_gram837_run0Rows.map Grid.ofRows
private theorem box17503_4_gram837_run0_eq : (box17503_4_gram831_right.bind (run row17503Orientation.signs 8 0x903191839381918391a4a083a381a041)) = box17503_4_gram837_run0 := by decide +kernel

private theorem box17503_4_gram837_run : box17503_4_gram831_right.bind (run row17503Orientation.signs 8 0x903191839381918391a4a083a381a041) = box17503_4_gram837_run0 :=
  box17503_4_gram837_run0_eq

private def box17503_4_gram837_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram837_run0 0 0 8 10 (-55391853107821) false).map Grid.toRows)
private def box17503_4_gram837_left : Option (Grid 11) := box17503_4_gram837_leftRows.map Grid.ofRows
private theorem box17503_4_gram837_left_eq : splitChild? row17503Orientation.signs box17503_4_gram837_run0 0 0 8 10 (-55391853107821) false = box17503_4_gram837_left := by decide +kernel

private def box17503_4_gram837_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram837_run0 0 0 8 10 (-55391853107821) true).map Grid.toRows)
private def box17503_4_gram837_right : Option (Grid 11) := box17503_4_gram837_rightRows.map Grid.ofRows
private theorem box17503_4_gram837_right_eq : splitChild? row17503Orientation.signs box17503_4_gram837_run0 0 0 8 10 (-55391853107821) true = box17503_4_gram837_right := by decide +kernel

private def box17503_4_gram838_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram837_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a25151a8a081))).map Grid.toRows)
private def box17503_4_gram838_run0 : Option (Grid 11) := box17503_4_gram838_run0Rows.map Grid.ofRows
private theorem box17503_4_gram838_run0_eq : (box17503_4_gram837_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a25151a8a081)) = box17503_4_gram838_run0 := by decide +kernel

private def box17503_4_gram838_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram838_run0.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a28582a0a285))).map Grid.toRows)
private def box17503_4_gram838_run8 : Option (Grid 11) := box17503_4_gram838_run8Rows.map Grid.ofRows
private theorem box17503_4_gram838_run8_eq : (box17503_4_gram838_run0.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a28582a0a285)) = box17503_4_gram838_run8 := by decide +kernel

private theorem box17503_4_gram838_run : box17503_4_gram837_left.bind (run row17503Orientation.signs 15 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a25151a8a081) = box17503_4_gram838_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a25151a8a081 box17503_4_gram838_run0_eq (box17503_4_gram838_run8_eq)

private def box17503_4_gram838_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram838_run8 0 0 1 8 (159150930339178) false).map Grid.toRows)
private def box17503_4_gram838_left : Option (Grid 11) := box17503_4_gram838_leftRows.map Grid.ofRows
private theorem box17503_4_gram838_left_eq : splitChild? row17503Orientation.signs box17503_4_gram838_run8 0 0 1 8 (159150930339178) false = box17503_4_gram838_left := by decide +kernel

private def box17503_4_gram838_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram838_run8 0 0 1 8 (159150930339178) true).map Grid.toRows)
private def box17503_4_gram838_right : Option (Grid 11) := box17503_4_gram838_rightRows.map Grid.ofRows
private theorem box17503_4_gram838_right_eq : splitChild? row17503Orientation.signs box17503_4_gram838_run8 0 0 1 8 (159150930339178) true = box17503_4_gram838_right := by decide +kernel

private def box17503_4_gram839_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram838_left.bind (run row17503Orientation.signs 8 0xa1422130321032a921a993a84298a985a2859285a943954354a1a9819381438182a021a053a851a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_4_gram839_run0 : Option (Grid 11) := box17503_4_gram839_run0Rows.map Grid.ofRows
private theorem box17503_4_gram839_run0_eq : (box17503_4_gram838_left.bind (run row17503Orientation.signs 8 0xa1422130321032a921a993a84298a985a2859285a943954354a1a9819381438182a021a053a851a8918484a1a381a0818031)) = box17503_4_gram839_run0 := by decide +kernel

private def box17503_4_gram839_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram839_run0.bind (run row17503Orientation.signs 8 0xa1422130321032a921a993a84298a985a2859285a943954354a1a9819381438182a0))).map Grid.toRows)
private def box17503_4_gram839_run8 : Option (Grid 11) := box17503_4_gram839_run8Rows.map Grid.ofRows
private theorem box17503_4_gram839_run8_eq : (box17503_4_gram839_run0.bind (run row17503Orientation.signs 8 0xa1422130321032a921a993a84298a985a2859285a943954354a1a9819381438182a0)) = box17503_4_gram839_run8 := by decide +kernel

private def box17503_4_gram839_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram839_run8.bind (run row17503Orientation.signs 8 0xa1422130321032a921a993a84298a985a285))).map Grid.toRows)
private def box17503_4_gram839_run16 : Option (Grid 11) := box17503_4_gram839_run16Rows.map Grid.ofRows
private theorem box17503_4_gram839_run16_eq : (box17503_4_gram839_run8.bind (run row17503Orientation.signs 8 0xa1422130321032a921a993a84298a985a285)) = box17503_4_gram839_run16 := by decide +kernel

private def box17503_4_gram839_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram839_run16.bind (run row17503Orientation.signs 1 0xa142))).map Grid.toRows)
private def box17503_4_gram839_run24 : Option (Grid 11) := box17503_4_gram839_run24Rows.map Grid.ofRows
private theorem box17503_4_gram839_run24_eq : (box17503_4_gram839_run16.bind (run row17503Orientation.signs 1 0xa142)) = box17503_4_gram839_run24 := by decide +kernel

private theorem box17503_4_gram839_run : box17503_4_gram838_left.bind (run row17503Orientation.signs 25 0xa1422130321032a921a993a84298a985a2859285a943954354a1a9819381438182a021a053a851a8918484a1a381a0818031) = box17503_4_gram839_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa1422130321032a921a993a84298a985a2859285a943954354a1a9819381438182a021a053a851a8918484a1a381a0818031 box17503_4_gram839_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa1422130321032a921a993a84298a985a2859285a943954354a1a9819381438182a0 box17503_4_gram839_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa1422130321032a921a993a84298a985a285 box17503_4_gram839_run16_eq (box17503_4_gram839_run24_eq)))

def box17503_4_gram839 : Tree 11 := .close 25 0xa1422130321032a921a993a84298a985a2859285a943954354a1a9819381438182a021a053a851a8918484a1a381a0818031
private theorem box17503_4_gram839_checked : box17503_4_gram839.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram838_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram839_run (by decide +kernel)

private def box17503_4_gram840_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram838_right.bind (run row17503Orientation.signs 8 0x809490a29052a2859285a943954354a193814381a94182a053a891a851a850a884a140a1a381a0818031))).map Grid.toRows)
private def box17503_4_gram840_run0 : Option (Grid 11) := box17503_4_gram840_run0Rows.map Grid.ofRows
private theorem box17503_4_gram840_run0_eq : (box17503_4_gram838_right.bind (run row17503Orientation.signs 8 0x809490a29052a2859285a943954354a193814381a94182a053a891a851a850a884a140a1a381a0818031)) = box17503_4_gram840_run0 := by decide +kernel

private def box17503_4_gram840_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram840_run0.bind (run row17503Orientation.signs 8 0x809490a29052a2859285a943954354a193814381a94182a053a8))).map Grid.toRows)
private def box17503_4_gram840_run8 : Option (Grid 11) := box17503_4_gram840_run8Rows.map Grid.ofRows
private theorem box17503_4_gram840_run8_eq : (box17503_4_gram840_run0.bind (run row17503Orientation.signs 8 0x809490a29052a2859285a943954354a193814381a94182a053a8)) = box17503_4_gram840_run8 := by decide +kernel

private def box17503_4_gram840_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram840_run8.bind (run row17503Orientation.signs 5 0x809490a29052a2859285))).map Grid.toRows)
private def box17503_4_gram840_run16 : Option (Grid 11) := box17503_4_gram840_run16Rows.map Grid.ofRows
private theorem box17503_4_gram840_run16_eq : (box17503_4_gram840_run8.bind (run row17503Orientation.signs 5 0x809490a29052a2859285)) = box17503_4_gram840_run16 := by decide +kernel

private theorem box17503_4_gram840_run : box17503_4_gram838_right.bind (run row17503Orientation.signs 21 0x809490a29052a2859285a943954354a193814381a94182a053a891a851a850a884a140a1a381a0818031) = box17503_4_gram840_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x809490a29052a2859285a943954354a193814381a94182a053a891a851a850a884a140a1a381a0818031 box17503_4_gram840_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x809490a29052a2859285a943954354a193814381a94182a053a8 box17503_4_gram840_run8_eq (box17503_4_gram840_run16_eq))

def box17503_4_gram840 : Tree 11 := .close 21 0x809490a29052a2859285a943954354a193814381a94182a053a891a851a850a884a140a1a381a0818031
private theorem box17503_4_gram840_checked : box17503_4_gram840.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram838_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram840_run (by decide +kernel)

def box17503_4_gram838 : Tree 11 := .split 15 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a25151a8a081 1 8 (159150930339178) box17503_4_gram839 box17503_4_gram840
private theorem box17503_4_gram838_checked : box17503_4_gram838.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram837_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram838_run box17503_4_gram838_left_eq box17503_4_gram838_right_eq box17503_4_gram839_checked box17503_4_gram840_checked

private def box17503_4_gram841_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram837_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a054a1a25153a851a8a081))).map Grid.toRows)
private def box17503_4_gram841_run0 : Option (Grid 11) := box17503_4_gram841_run0Rows.map Grid.ofRows
private theorem box17503_4_gram841_run0_eq : (box17503_4_gram837_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a054a1a25153a851a8a081)) = box17503_4_gram841_run0 := by decide +kernel

private def box17503_4_gram841_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram841_run0.bind (run row17503Orientation.signs 5 0xa28582a0a28582a0a285))).map Grid.toRows)
private def box17503_4_gram841_run8 : Option (Grid 11) := box17503_4_gram841_run8Rows.map Grid.ofRows
private theorem box17503_4_gram841_run8_eq : (box17503_4_gram841_run0.bind (run row17503Orientation.signs 5 0xa28582a0a28582a0a285)) = box17503_4_gram841_run8 := by decide +kernel

private theorem box17503_4_gram841_run : box17503_4_gram837_right.bind (run row17503Orientation.signs 13 0xa28582a0a28582a0a28582a0a28582a054a1a25153a851a8a081) = box17503_4_gram841_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa28582a0a28582a0a28582a0a28582a054a1a25153a851a8a081 box17503_4_gram841_run0_eq (box17503_4_gram841_run8_eq)

private def box17503_4_gram841_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram841_run8 0 0 1 8 (159150930339178) false).map Grid.toRows)
private def box17503_4_gram841_left : Option (Grid 11) := box17503_4_gram841_leftRows.map Grid.ofRows
private theorem box17503_4_gram841_left_eq : splitChild? row17503Orientation.signs box17503_4_gram841_run8 0 0 1 8 (159150930339178) false = box17503_4_gram841_left := by decide +kernel

private def box17503_4_gram841_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram841_run8 0 0 1 8 (159150930339178) true).map Grid.toRows)
private def box17503_4_gram841_right : Option (Grid 11) := box17503_4_gram841_rightRows.map Grid.ofRows
private theorem box17503_4_gram841_right_eq : splitChild? row17503Orientation.signs box17503_4_gram841_run8 0 0 1 8 (159150930339178) true = box17503_4_gram841_right := by decide +kernel

private def box17503_4_gram842_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram841_left.bind (run row17503Orientation.signs 8 0x429882a742a772969276a285928597a49543a98287a174a154a192a142a1a9817451725182a042a021a075a853a851a8918487a384a1a3814381a0818031))).map Grid.toRows)
private def box17503_4_gram842_run0 : Option (Grid 11) := box17503_4_gram842_run0Rows.map Grid.ofRows
private theorem box17503_4_gram842_run0_eq : (box17503_4_gram841_left.bind (run row17503Orientation.signs 8 0x429882a742a772969276a285928597a49543a98287a174a154a192a142a1a9817451725182a042a021a075a853a851a8918487a384a1a3814381a0818031)) = box17503_4_gram842_run0 := by decide +kernel

private def box17503_4_gram842_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram842_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276a285928597a49543a98287a174a154a192a142a1a9817451725182a042a021a075a853a8))).map Grid.toRows)
private def box17503_4_gram842_run8 : Option (Grid 11) := box17503_4_gram842_run8Rows.map Grid.ofRows
private theorem box17503_4_gram842_run8_eq : (box17503_4_gram842_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276a285928597a49543a98287a174a154a192a142a1a9817451725182a042a021a075a853a8)) = box17503_4_gram842_run8 := by decide +kernel

private def box17503_4_gram842_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram842_run8.bind (run row17503Orientation.signs 8 0x429882a742a772969276a285928597a49543a98287a174a154a192a142a1))).map Grid.toRows)
private def box17503_4_gram842_run16 : Option (Grid 11) := box17503_4_gram842_run16Rows.map Grid.ofRows
private theorem box17503_4_gram842_run16_eq : (box17503_4_gram842_run8.bind (run row17503Orientation.signs 8 0x429882a742a772969276a285928597a49543a98287a174a154a192a142a1)) = box17503_4_gram842_run16 := by decide +kernel

private def box17503_4_gram842_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram842_run16.bind (run row17503Orientation.signs 7 0x429882a742a772969276a2859285))).map Grid.toRows)
private def box17503_4_gram842_run24 : Option (Grid 11) := box17503_4_gram842_run24Rows.map Grid.ofRows
private theorem box17503_4_gram842_run24_eq : (box17503_4_gram842_run16.bind (run row17503Orientation.signs 7 0x429882a742a772969276a2859285)) = box17503_4_gram842_run24 := by decide +kernel

private theorem box17503_4_gram842_run : box17503_4_gram841_left.bind (run row17503Orientation.signs 31 0x429882a742a772969276a285928597a49543a98287a174a154a192a142a1a9817451725182a042a021a075a853a851a8918487a384a1a3814381a0818031) = box17503_4_gram842_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x429882a742a772969276a285928597a49543a98287a174a154a192a142a1a9817451725182a042a021a075a853a851a8918487a384a1a3814381a0818031 box17503_4_gram842_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x429882a742a772969276a285928597a49543a98287a174a154a192a142a1a9817451725182a042a021a075a853a8 box17503_4_gram842_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x429882a742a772969276a285928597a49543a98287a174a154a192a142a1 box17503_4_gram842_run16_eq (box17503_4_gram842_run24_eq)))

def box17503_4_gram842 : Tree 11 := .close 31 0x429882a742a772969276a285928597a49543a98287a174a154a192a142a1a9817451725182a042a021a075a853a851a8918487a384a1a3814381a0818031
private theorem box17503_4_gram842_checked : box17503_4_gram842.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram841_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram842_run (by decide +kernel)

private def box17503_4_gram843_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram841_right.bind (run row17503Orientation.signs 8 0x9052504290a150a1a041a980a94095a84298409892859084a9439543905254a192a1938143814081a94182a021a053a851a850a891849183954384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_4_gram843_run0 : Option (Grid 11) := box17503_4_gram843_run0Rows.map Grid.ofRows
private theorem box17503_4_gram843_run0_eq : (box17503_4_gram841_right.bind (run row17503Orientation.signs 8 0x9052504290a150a1a041a980a94095a84298409892859084a9439543905254a192a1938143814081a94182a021a053a851a850a891849183954384a1a38193814381a0818031)) = box17503_4_gram843_run0 := by decide +kernel

private def box17503_4_gram843_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram843_run0.bind (run row17503Orientation.signs 8 0x9052504290a150a1a041a980a94095a84298409892859084a9439543905254a192a1938143814081a94182a021a053a851a850a89184))).map Grid.toRows)
private def box17503_4_gram843_run8 : Option (Grid 11) := box17503_4_gram843_run8Rows.map Grid.ofRows
private theorem box17503_4_gram843_run8_eq : (box17503_4_gram843_run0.bind (run row17503Orientation.signs 8 0x9052504290a150a1a041a980a94095a84298409892859084a9439543905254a192a1938143814081a94182a021a053a851a850a89184)) = box17503_4_gram843_run8 := by decide +kernel

private def box17503_4_gram843_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram843_run8.bind (run row17503Orientation.signs 8 0x9052504290a150a1a041a980a94095a84298409892859084a9439543905254a192a193814381))).map Grid.toRows)
private def box17503_4_gram843_run16 : Option (Grid 11) := box17503_4_gram843_run16Rows.map Grid.ofRows
private theorem box17503_4_gram843_run16_eq : (box17503_4_gram843_run8.bind (run row17503Orientation.signs 8 0x9052504290a150a1a041a980a94095a84298409892859084a9439543905254a192a193814381)) = box17503_4_gram843_run16 := by decide +kernel

private def box17503_4_gram843_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram843_run16.bind (run row17503Orientation.signs 8 0x9052504290a150a1a041a980a94095a8429840989285))).map Grid.toRows)
private def box17503_4_gram843_run24 : Option (Grid 11) := box17503_4_gram843_run24Rows.map Grid.ofRows
private theorem box17503_4_gram843_run24_eq : (box17503_4_gram843_run16.bind (run row17503Orientation.signs 8 0x9052504290a150a1a041a980a94095a8429840989285)) = box17503_4_gram843_run24 := by decide +kernel

private def box17503_4_gram843_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram843_run24.bind (run row17503Orientation.signs 3 0x9052504290a1))).map Grid.toRows)
private def box17503_4_gram843_run32 : Option (Grid 11) := box17503_4_gram843_run32Rows.map Grid.ofRows
private theorem box17503_4_gram843_run32_eq : (box17503_4_gram843_run24.bind (run row17503Orientation.signs 3 0x9052504290a1)) = box17503_4_gram843_run32 := by decide +kernel

private theorem box17503_4_gram843_run : box17503_4_gram841_right.bind (run row17503Orientation.signs 35 0x9052504290a150a1a041a980a94095a84298409892859084a9439543905254a192a1938143814081a94182a021a053a851a850a891849183954384a1a38193814381a0818031) = box17503_4_gram843_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x9052504290a150a1a041a980a94095a84298409892859084a9439543905254a192a1938143814081a94182a021a053a851a850a891849183954384a1a38193814381a0818031 box17503_4_gram843_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x9052504290a150a1a041a980a94095a84298409892859084a9439543905254a192a1938143814081a94182a021a053a851a850a89184 box17503_4_gram843_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x9052504290a150a1a041a980a94095a84298409892859084a9439543905254a192a193814381 box17503_4_gram843_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x9052504290a150a1a041a980a94095a8429840989285 box17503_4_gram843_run24_eq (box17503_4_gram843_run32_eq))))

def box17503_4_gram843 : Tree 11 := .close 35 0x9052504290a150a1a041a980a94095a84298409892859084a9439543905254a192a1938143814081a94182a021a053a851a850a891849183954384a1a38193814381a0818031
private theorem box17503_4_gram843_checked : box17503_4_gram843.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram841_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram843_run (by decide +kernel)

def box17503_4_gram841 : Tree 11 := .split 13 0xa28582a0a28582a0a28582a0a28582a054a1a25153a851a8a081 1 8 (159150930339178) box17503_4_gram842 box17503_4_gram843
private theorem box17503_4_gram841_checked : box17503_4_gram841.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram837_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram841_run box17503_4_gram841_left_eq box17503_4_gram841_right_eq box17503_4_gram842_checked box17503_4_gram843_checked

def box17503_4_gram837 : Tree 11 := .split 8 0x903191839381918391a4a083a381a041 8 10 (-55391853107821) box17503_4_gram838 box17503_4_gram841
private theorem box17503_4_gram837_checked : box17503_4_gram837.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram831_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram837_run box17503_4_gram837_left_eq box17503_4_gram837_right_eq box17503_4_gram838_checked box17503_4_gram841_checked

def box17503_4_gram831 : Tree 11 := .split 1 0x8031 1 10 (132287420100097) box17503_4_gram832 box17503_4_gram837
private theorem box17503_4_gram831_checked : box17503_4_gram831.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram830_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram831_run box17503_4_gram831_left_eq box17503_4_gram831_right_eq box17503_4_gram832_checked box17503_4_gram837_checked

private def box17503_4_gram844_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram830_right.bind (run row17503Orientation.signs 6 0x918393819183938191838431))).map Grid.toRows)
private def box17503_4_gram844_run0 : Option (Grid 11) := box17503_4_gram844_run0Rows.map Grid.ofRows
private theorem box17503_4_gram844_run0_eq : (box17503_4_gram830_right.bind (run row17503Orientation.signs 6 0x918393819183938191838431)) = box17503_4_gram844_run0 := by decide +kernel

private theorem box17503_4_gram844_run : box17503_4_gram830_right.bind (run row17503Orientation.signs 6 0x918393819183938191838431) = box17503_4_gram844_run0 :=
  box17503_4_gram844_run0_eq

private def box17503_4_gram844_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram844_run0 0 0 1 10 (132287420100097) false).map Grid.toRows)
private def box17503_4_gram844_left : Option (Grid 11) := box17503_4_gram844_leftRows.map Grid.ofRows
private theorem box17503_4_gram844_left_eq : splitChild? row17503Orientation.signs box17503_4_gram844_run0 0 0 1 10 (132287420100097) false = box17503_4_gram844_left := by decide +kernel

private def box17503_4_gram844_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram844_run0 0 0 1 10 (132287420100097) true).map Grid.toRows)
private def box17503_4_gram844_right : Option (Grid 11) := box17503_4_gram844_rightRows.map Grid.ofRows
private theorem box17503_4_gram844_right_eq : splitChild? row17503Orientation.signs box17503_4_gram844_run0 0 0 1 10 (132287420100097) true = box17503_4_gram844_right := by decide +kernel

private def box17503_4_gram845_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram844_left.bind (run row17503Orientation.signs 6 0x54a1a94151a891839381a371))).map Grid.toRows)
private def box17503_4_gram845_run0 : Option (Grid 11) := box17503_4_gram845_run0Rows.map Grid.ofRows
private theorem box17503_4_gram845_run0_eq : (box17503_4_gram844_left.bind (run row17503Orientation.signs 6 0x54a1a94151a891839381a371)) = box17503_4_gram845_run0 := by decide +kernel

private theorem box17503_4_gram845_run : box17503_4_gram844_left.bind (run row17503Orientation.signs 6 0x54a1a94151a891839381a371) = box17503_4_gram845_run0 :=
  box17503_4_gram845_run0_eq

private def box17503_4_gram845_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram845_run0 0 0 8 10 (-55391853107821) false).map Grid.toRows)
private def box17503_4_gram845_left : Option (Grid 11) := box17503_4_gram845_leftRows.map Grid.ofRows
private theorem box17503_4_gram845_left_eq : splitChild? row17503Orientation.signs box17503_4_gram845_run0 0 0 8 10 (-55391853107821) false = box17503_4_gram845_left := by decide +kernel

private def box17503_4_gram845_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram845_run0 0 0 8 10 (-55391853107821) true).map Grid.toRows)
private def box17503_4_gram845_right : Option (Grid 11) := box17503_4_gram845_rightRows.map Grid.ofRows
private theorem box17503_4_gram845_right_eq : splitChild? row17503Orientation.signs box17503_4_gram845_run0 0 0 8 10 (-55391853107821) true = box17503_4_gram845_right := by decide +kernel

private def box17503_4_gram846_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram845_left.bind (run row17503Orientation.signs 4 0x74a1745175a151a8))).map Grid.toRows)
private def box17503_4_gram846_run0 : Option (Grid 11) := box17503_4_gram846_run0Rows.map Grid.ofRows
private theorem box17503_4_gram846_run0_eq : (box17503_4_gram845_left.bind (run row17503Orientation.signs 4 0x74a1745175a151a8)) = box17503_4_gram846_run0 := by decide +kernel

private theorem box17503_4_gram846_run : box17503_4_gram845_left.bind (run row17503Orientation.signs 4 0x74a1745175a151a8) = box17503_4_gram846_run0 :=
  box17503_4_gram846_run0_eq

private def box17503_4_gram846_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram846_run0 0 0 1 8 (183961682953278) false).map Grid.toRows)
private def box17503_4_gram846_left : Option (Grid 11) := box17503_4_gram846_leftRows.map Grid.ofRows
private theorem box17503_4_gram846_left_eq : splitChild? row17503Orientation.signs box17503_4_gram846_run0 0 0 1 8 (183961682953278) false = box17503_4_gram846_left := by decide +kernel

private def box17503_4_gram846_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram846_run0 0 0 1 8 (183961682953278) true).map Grid.toRows)
private def box17503_4_gram846_right : Option (Grid 11) := box17503_4_gram846_rightRows.map Grid.ofRows
private theorem box17503_4_gram846_right_eq : splitChild? row17503Orientation.signs box17503_4_gram846_run0 0 0 1 8 (183961682953278) true = box17503_4_gram846_right := by decide +kernel

private def box17503_4_gram847_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram846_left.bind (run row17503Orientation.signs 8 0x429882a742a772969276a285928597a495437251425182a021a093a8a985954387a175a154a14381a251a941215053a851a850a887a3918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_4_gram847_run0 : Option (Grid 11) := box17503_4_gram847_run0Rows.map Grid.ofRows
private theorem box17503_4_gram847_run0_eq : (box17503_4_gram846_left.bind (run row17503Orientation.signs 8 0x429882a742a772969276a285928597a495437251425182a021a093a8a985954387a175a154a14381a251a941215053a851a850a887a3918384a1a3819381a0818031)) = box17503_4_gram847_run0 := by decide +kernel

private def box17503_4_gram847_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram847_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276a285928597a495437251425182a021a093a8a985954387a175a154a14381a251a941215053a851a8))).map Grid.toRows)
private def box17503_4_gram847_run8 : Option (Grid 11) := box17503_4_gram847_run8Rows.map Grid.ofRows
private theorem box17503_4_gram847_run8_eq : (box17503_4_gram847_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276a285928597a495437251425182a021a093a8a985954387a175a154a14381a251a941215053a851a8)) = box17503_4_gram847_run8 := by decide +kernel

private def box17503_4_gram847_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram847_run8.bind (run row17503Orientation.signs 8 0x429882a742a772969276a285928597a495437251425182a021a093a8a985954387a1))).map Grid.toRows)
private def box17503_4_gram847_run16 : Option (Grid 11) := box17503_4_gram847_run16Rows.map Grid.ofRows
private theorem box17503_4_gram847_run16_eq : (box17503_4_gram847_run8.bind (run row17503Orientation.signs 8 0x429882a742a772969276a285928597a495437251425182a021a093a8a985954387a1)) = box17503_4_gram847_run16 := by decide +kernel

private def box17503_4_gram847_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram847_run16.bind (run row17503Orientation.signs 8 0x429882a742a772969276a285928597a49543))).map Grid.toRows)
private def box17503_4_gram847_run24 : Option (Grid 11) := box17503_4_gram847_run24Rows.map Grid.ofRows
private theorem box17503_4_gram847_run24_eq : (box17503_4_gram847_run16.bind (run row17503Orientation.signs 8 0x429882a742a772969276a285928597a49543)) = box17503_4_gram847_run24 := by decide +kernel

private def box17503_4_gram847_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram847_run24.bind (run row17503Orientation.signs 1 0x4298))).map Grid.toRows)
private def box17503_4_gram847_run32 : Option (Grid 11) := box17503_4_gram847_run32Rows.map Grid.ofRows
private theorem box17503_4_gram847_run32_eq : (box17503_4_gram847_run24.bind (run row17503Orientation.signs 1 0x4298)) = box17503_4_gram847_run32 := by decide +kernel

private theorem box17503_4_gram847_run : box17503_4_gram846_left.bind (run row17503Orientation.signs 33 0x429882a742a772969276a285928597a495437251425182a021a093a8a985954387a175a154a14381a251a941215053a851a850a887a3918384a1a3819381a0818031) = box17503_4_gram847_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x429882a742a772969276a285928597a495437251425182a021a093a8a985954387a175a154a14381a251a941215053a851a850a887a3918384a1a3819381a0818031 box17503_4_gram847_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x429882a742a772969276a285928597a495437251425182a021a093a8a985954387a175a154a14381a251a941215053a851a8 box17503_4_gram847_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x429882a742a772969276a285928597a495437251425182a021a093a8a985954387a1 box17503_4_gram847_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x429882a742a772969276a285928597a49543 box17503_4_gram847_run24_eq (box17503_4_gram847_run32_eq))))

def box17503_4_gram847 : Tree 11 := .close 33 0x429882a742a772969276a285928597a495437251425182a021a093a8a985954387a175a154a14381a251a941215053a851a850a887a3918384a1a3819381a0818031
private theorem box17503_4_gram847_checked : box17503_4_gram847.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram846_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram847_run (by decide +kernel)

private def box17503_4_gram848_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram846_right.bind (run row17503Orientation.signs 8 0x905292a1a94190319180913093a89276905297a192a1a391a941903195a891a4a94393a891a8a985a943954354a193814381a2517251215053a891a851a850a884a150a1a381a0818031))).map Grid.toRows)
private def box17503_4_gram848_run0 : Option (Grid 11) := box17503_4_gram848_run0Rows.map Grid.ofRows
private theorem box17503_4_gram848_run0_eq : (box17503_4_gram846_right.bind (run row17503Orientation.signs 8 0x905292a1a94190319180913093a89276905297a192a1a391a941903195a891a4a94393a891a8a985a943954354a193814381a2517251215053a891a851a850a884a150a1a381a0818031)) = box17503_4_gram848_run0 := by decide +kernel

private def box17503_4_gram848_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram848_run0.bind (run row17503Orientation.signs 8 0x905292a1a94190319180913093a89276905297a192a1a391a941903195a891a4a94393a891a8a985a943954354a193814381a2517251215053a8))).map Grid.toRows)
private def box17503_4_gram848_run8 : Option (Grid 11) := box17503_4_gram848_run8Rows.map Grid.ofRows
private theorem box17503_4_gram848_run8_eq : (box17503_4_gram848_run0.bind (run row17503Orientation.signs 8 0x905292a1a94190319180913093a89276905297a192a1a391a941903195a891a4a94393a891a8a985a943954354a193814381a2517251215053a8)) = box17503_4_gram848_run8 := by decide +kernel

private def box17503_4_gram848_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram848_run8.bind (run row17503Orientation.signs 8 0x905292a1a94190319180913093a89276905297a192a1a391a941903195a891a4a94393a891a8a985a943))).map Grid.toRows)
private def box17503_4_gram848_run16 : Option (Grid 11) := box17503_4_gram848_run16Rows.map Grid.ofRows
private theorem box17503_4_gram848_run16_eq : (box17503_4_gram848_run8.bind (run row17503Orientation.signs 8 0x905292a1a94190319180913093a89276905297a192a1a391a941903195a891a4a94393a891a8a985a943)) = box17503_4_gram848_run16 := by decide +kernel

private def box17503_4_gram848_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram848_run16.bind (run row17503Orientation.signs 8 0x905292a1a94190319180913093a89276905297a192a1a391a941))).map Grid.toRows)
private def box17503_4_gram848_run24 : Option (Grid 11) := box17503_4_gram848_run24Rows.map Grid.ofRows
private theorem box17503_4_gram848_run24_eq : (box17503_4_gram848_run16.bind (run row17503Orientation.signs 8 0x905292a1a94190319180913093a89276905297a192a1a391a941)) = box17503_4_gram848_run24 := by decide +kernel

private def box17503_4_gram848_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram848_run24.bind (run row17503Orientation.signs 5 0x905292a1a94190319180))).map Grid.toRows)
private def box17503_4_gram848_run32 : Option (Grid 11) := box17503_4_gram848_run32Rows.map Grid.ofRows
private theorem box17503_4_gram848_run32_eq : (box17503_4_gram848_run24.bind (run row17503Orientation.signs 5 0x905292a1a94190319180)) = box17503_4_gram848_run32 := by decide +kernel

private theorem box17503_4_gram848_run : box17503_4_gram846_right.bind (run row17503Orientation.signs 37 0x905292a1a94190319180913093a89276905297a192a1a391a941903195a891a4a94393a891a8a985a943954354a193814381a2517251215053a891a851a850a884a150a1a381a0818031) = box17503_4_gram848_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x905292a1a94190319180913093a89276905297a192a1a391a941903195a891a4a94393a891a8a985a943954354a193814381a2517251215053a891a851a850a884a150a1a381a0818031 box17503_4_gram848_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x905292a1a94190319180913093a89276905297a192a1a391a941903195a891a4a94393a891a8a985a943954354a193814381a2517251215053a8 box17503_4_gram848_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x905292a1a94190319180913093a89276905297a192a1a391a941903195a891a4a94393a891a8a985a943 box17503_4_gram848_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x905292a1a94190319180913093a89276905297a192a1a391a941 box17503_4_gram848_run24_eq (box17503_4_gram848_run32_eq))))

def box17503_4_gram848 : Tree 11 := .close 37 0x905292a1a94190319180913093a89276905297a192a1a391a941903195a891a4a94393a891a8a985a943954354a193814381a2517251215053a891a851a850a884a150a1a381a0818031
private theorem box17503_4_gram848_checked : box17503_4_gram848.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram846_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram848_run (by decide +kernel)

def box17503_4_gram846 : Tree 11 := .split 4 0x74a1745175a151a8 1 8 (183961682953278) box17503_4_gram847 box17503_4_gram848
private theorem box17503_4_gram846_checked : box17503_4_gram846.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram845_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram846_run box17503_4_gram846_left_eq box17503_4_gram846_right_eq box17503_4_gram847_checked box17503_4_gram848_checked

private def box17503_4_gram849_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram845_right.bind (run row17503Orientation.signs 8 0x87a571a475a174a17451a25175a851a887a3a381))).map Grid.toRows)
private def box17503_4_gram849_run0 : Option (Grid 11) := box17503_4_gram849_run0Rows.map Grid.ofRows
private theorem box17503_4_gram849_run0_eq : (box17503_4_gram845_right.bind (run row17503Orientation.signs 8 0x87a571a475a174a17451a25175a851a887a3a381)) = box17503_4_gram849_run0 := by decide +kernel

private def box17503_4_gram849_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram849_run0.bind (run row17503Orientation.signs 2 0x87a571a4))).map Grid.toRows)
private def box17503_4_gram849_run8 : Option (Grid 11) := box17503_4_gram849_run8Rows.map Grid.ofRows
private theorem box17503_4_gram849_run8_eq : (box17503_4_gram849_run0.bind (run row17503Orientation.signs 2 0x87a571a4)) = box17503_4_gram849_run8 := by decide +kernel

private theorem box17503_4_gram849_run : box17503_4_gram845_right.bind (run row17503Orientation.signs 10 0x87a571a475a174a17451a25175a851a887a3a381) = box17503_4_gram849_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x87a571a475a174a17451a25175a851a887a3a381 box17503_4_gram849_run0_eq (box17503_4_gram849_run8_eq)

private def box17503_4_gram849_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram849_run8 0 0 1 8 (183961682953278) false).map Grid.toRows)
private def box17503_4_gram849_left : Option (Grid 11) := box17503_4_gram849_leftRows.map Grid.ofRows
private theorem box17503_4_gram849_left_eq : splitChild? row17503Orientation.signs box17503_4_gram849_run8 0 0 1 8 (183961682953278) false = box17503_4_gram849_left := by decide +kernel

private def box17503_4_gram849_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram849_run8 0 0 1 8 (183961682953278) true).map Grid.toRows)
private def box17503_4_gram849_right : Option (Grid 11) := box17503_4_gram849_rightRows.map Grid.ofRows
private theorem box17503_4_gram849_right_eq : splitChild? row17503Orientation.signs box17503_4_gram849_run8 0 0 1 8 (183961682953278) true = box17503_4_gram849_right := by decide +kernel

private def box17503_4_gram850_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram849_left.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285954397a1978172514251a94182a021a0a285918375a154a182a093a853a851a8918487a184a1a38193814381a0818031))).map Grid.toRows)
private def box17503_4_gram850_run0 : Option (Grid 11) := box17503_4_gram850_run0Rows.map Grid.ofRows
private theorem box17503_4_gram850_run0_eq : (box17503_4_gram849_left.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285954397a1978172514251a94182a021a0a285918375a154a182a093a853a851a8918487a184a1a38193814381a0818031)) = box17503_4_gram850_run0 := by decide +kernel

private def box17503_4_gram850_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram850_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285954397a1978172514251a94182a021a0a285918375a154a182a093a853a851a8))).map Grid.toRows)
private def box17503_4_gram850_run8 : Option (Grid 11) := box17503_4_gram850_run8Rows.map Grid.ofRows
private theorem box17503_4_gram850_run8_eq : (box17503_4_gram850_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285954397a1978172514251a94182a021a0a285918375a154a182a093a853a851a8)) = box17503_4_gram850_run8 := by decide +kernel

private def box17503_4_gram850_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram850_run8.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285954397a1978172514251a94182a021a0))).map Grid.toRows)
private def box17503_4_gram850_run16 : Option (Grid 11) := box17503_4_gram850_run16Rows.map Grid.ofRows
private theorem box17503_4_gram850_run16_eq : (box17503_4_gram850_run8.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285954397a1978172514251a94182a021a0)) = box17503_4_gram850_run16 := by decide +kernel

private def box17503_4_gram850_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram850_run16.bind (run row17503Orientation.signs 7 0x429882a742a772969276a2859285))).map Grid.toRows)
private def box17503_4_gram850_run24 : Option (Grid 11) := box17503_4_gram850_run24Rows.map Grid.ofRows
private theorem box17503_4_gram850_run24_eq : (box17503_4_gram850_run16.bind (run row17503Orientation.signs 7 0x429882a742a772969276a2859285)) = box17503_4_gram850_run24 := by decide +kernel

private theorem box17503_4_gram850_run : box17503_4_gram849_left.bind (run row17503Orientation.signs 31 0x429882a742a772969276a2859285954397a1978172514251a94182a021a0a285918375a154a182a093a853a851a8918487a184a1a38193814381a0818031) = box17503_4_gram850_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x429882a742a772969276a2859285954397a1978172514251a94182a021a0a285918375a154a182a093a853a851a8918487a184a1a38193814381a0818031 box17503_4_gram850_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x429882a742a772969276a2859285954397a1978172514251a94182a021a0a285918375a154a182a093a853a851a8 box17503_4_gram850_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x429882a742a772969276a2859285954397a1978172514251a94182a021a0 box17503_4_gram850_run16_eq (box17503_4_gram850_run24_eq)))

def box17503_4_gram850 : Tree 11 := .close 31 0x429882a742a772969276a2859285954397a1978172514251a94182a021a0a285918375a154a182a093a853a851a8918487a184a1a38193814381a0818031
private theorem box17503_4_gram850_checked : box17503_4_gram850.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram849_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram850_run (by decide +kernel)

private def box17503_4_gram851_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram849_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859285976297a192a17251a94182a021a095a87296a285928597a491a49183a94382a095a893a8a985a285a943954354a1438182a093a853a851a884a1a3819381a0818031))).map Grid.toRows)
private def box17503_4_gram851_run0 : Option (Grid 11) := box17503_4_gram851_run0Rows.map Grid.ofRows
private theorem box17503_4_gram851_run0_eq : (box17503_4_gram849_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859285976297a192a17251a94182a021a095a87296a285928597a491a49183a94382a095a893a8a985a285a943954354a1438182a093a853a851a884a1a3819381a0818031)) = box17503_4_gram851_run0 := by decide +kernel

private def box17503_4_gram851_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram851_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859285976297a192a17251a94182a021a095a87296a285928597a491a49183a94382a095a893a8a985a285a943954354a1438182a0))).map Grid.toRows)
private def box17503_4_gram851_run8 : Option (Grid 11) := box17503_4_gram851_run8Rows.map Grid.ofRows
private theorem box17503_4_gram851_run8_eq : (box17503_4_gram851_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859285976297a192a17251a94182a021a095a87296a285928597a491a49183a94382a095a893a8a985a285a943954354a1438182a0)) = box17503_4_gram851_run8 := by decide +kernel

private def box17503_4_gram851_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram851_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859285976297a192a17251a94182a021a095a87296a285928597a491a49183a94382a095a8))).map Grid.toRows)
private def box17503_4_gram851_run16 : Option (Grid 11) := box17503_4_gram851_run16Rows.map Grid.ofRows
private theorem box17503_4_gram851_run16_eq : (box17503_4_gram851_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859285976297a192a17251a94182a021a095a87296a285928597a491a49183a94382a095a8)) = box17503_4_gram851_run16 := by decide +kernel

private def box17503_4_gram851_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram851_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859285976297a192a17251a94182a021a095a87296))).map Grid.toRows)
private def box17503_4_gram851_run24 : Option (Grid 11) := box17503_4_gram851_run24Rows.map Grid.ofRows
private theorem box17503_4_gram851_run24_eq : (box17503_4_gram851_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859285976297a192a17251a94182a021a095a87296)) = box17503_4_gram851_run24 := by decide +kernel

private def box17503_4_gram851_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram851_run24.bind (run row17503Orientation.signs 7 0x21a7219772969276a28592859762))).map Grid.toRows)
private def box17503_4_gram851_run32 : Option (Grid 11) := box17503_4_gram851_run32Rows.map Grid.ofRows
private theorem box17503_4_gram851_run32_eq : (box17503_4_gram851_run24.bind (run row17503Orientation.signs 7 0x21a7219772969276a28592859762)) = box17503_4_gram851_run32 := by decide +kernel

private theorem box17503_4_gram851_run : box17503_4_gram849_right.bind (run row17503Orientation.signs 39 0x21a7219772969276a2859285976297a192a17251a94182a021a095a87296a285928597a491a49183a94382a095a893a8a985a285a943954354a1438182a093a853a851a884a1a3819381a0818031) = box17503_4_gram851_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x21a7219772969276a2859285976297a192a17251a94182a021a095a87296a285928597a491a49183a94382a095a893a8a985a285a943954354a1438182a093a853a851a884a1a3819381a0818031 box17503_4_gram851_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x21a7219772969276a2859285976297a192a17251a94182a021a095a87296a285928597a491a49183a94382a095a893a8a985a285a943954354a1438182a0 box17503_4_gram851_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x21a7219772969276a2859285976297a192a17251a94182a021a095a87296a285928597a491a49183a94382a095a8 box17503_4_gram851_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x21a7219772969276a2859285976297a192a17251a94182a021a095a87296 box17503_4_gram851_run24_eq (box17503_4_gram851_run32_eq))))

def box17503_4_gram851 : Tree 11 := .close 39 0x21a7219772969276a2859285976297a192a17251a94182a021a095a87296a285928597a491a49183a94382a095a893a8a985a285a943954354a1438182a093a853a851a884a1a3819381a0818031
private theorem box17503_4_gram851_checked : box17503_4_gram851.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram849_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram851_run (by decide +kernel)

def box17503_4_gram849 : Tree 11 := .split 10 0x87a571a475a174a17451a25175a851a887a3a381 1 8 (183961682953278) box17503_4_gram850 box17503_4_gram851
private theorem box17503_4_gram849_checked : box17503_4_gram849.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram845_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram849_run box17503_4_gram849_left_eq box17503_4_gram849_right_eq box17503_4_gram850_checked box17503_4_gram851_checked

def box17503_4_gram845 : Tree 11 := .split 6 0x54a1a94151a891839381a371 8 10 (-55391853107821) box17503_4_gram846 box17503_4_gram849
private theorem box17503_4_gram845_checked : box17503_4_gram845.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram844_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram845_run box17503_4_gram845_left_eq box17503_4_gram845_right_eq box17503_4_gram846_checked box17503_4_gram849_checked

private def box17503_4_gram852_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram844_right.bind (run row17503Orientation.signs 4 0x91a451a49381a371))).map Grid.toRows)
private def box17503_4_gram852_run0 : Option (Grid 11) := box17503_4_gram852_run0Rows.map Grid.ofRows
private theorem box17503_4_gram852_run0_eq : (box17503_4_gram844_right.bind (run row17503Orientation.signs 4 0x91a451a49381a371)) = box17503_4_gram852_run0 := by decide +kernel

private theorem box17503_4_gram852_run : box17503_4_gram844_right.bind (run row17503Orientation.signs 4 0x91a451a49381a371) = box17503_4_gram852_run0 :=
  box17503_4_gram852_run0_eq

private def box17503_4_gram852_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram852_run0 0 0 8 10 (-55391853107821) false).map Grid.toRows)
private def box17503_4_gram852_left : Option (Grid 11) := box17503_4_gram852_leftRows.map Grid.ofRows
private theorem box17503_4_gram852_left_eq : splitChild? row17503Orientation.signs box17503_4_gram852_run0 0 0 8 10 (-55391853107821) false = box17503_4_gram852_left := by decide +kernel

private def box17503_4_gram852_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram852_run0 0 0 8 10 (-55391853107821) true).map Grid.toRows)
private def box17503_4_gram852_right : Option (Grid 11) := box17503_4_gram852_rightRows.map Grid.ofRows
private theorem box17503_4_gram852_right_eq : splitChild? row17503Orientation.signs box17503_4_gram852_run0 0 0 8 10 (-55391853107821) true = box17503_4_gram852_right := by decide +kernel

private def box17503_4_gram853_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram852_left.bind (run row17503Orientation.signs 7 0x93a854a1a94153a891a851a884a1))).map Grid.toRows)
private def box17503_4_gram853_run0 : Option (Grid 11) := box17503_4_gram853_run0Rows.map Grid.ofRows
private theorem box17503_4_gram853_run0_eq : (box17503_4_gram852_left.bind (run row17503Orientation.signs 7 0x93a854a1a94153a891a851a884a1)) = box17503_4_gram853_run0 := by decide +kernel

private theorem box17503_4_gram853_run : box17503_4_gram852_left.bind (run row17503Orientation.signs 7 0x93a854a1a94153a891a851a884a1) = box17503_4_gram853_run0 :=
  box17503_4_gram853_run0_eq

private def box17503_4_gram853_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram853_run0 0 0 1 8 (183961682953278) false).map Grid.toRows)
private def box17503_4_gram853_left : Option (Grid 11) := box17503_4_gram853_leftRows.map Grid.ofRows
private theorem box17503_4_gram853_left_eq : splitChild? row17503Orientation.signs box17503_4_gram853_run0 0 0 1 8 (183961682953278) false = box17503_4_gram853_left := by decide +kernel

private def box17503_4_gram853_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram853_run0 0 0 1 8 (183961682953278) true).map Grid.toRows)
private def box17503_4_gram853_right : Option (Grid 11) := box17503_4_gram853_rightRows.map Grid.ofRows
private theorem box17503_4_gram853_right_eq : splitChild? row17503Orientation.signs box17503_4_gram853_run0 0 0 1 8 (183961682953278) true = box17503_4_gram853_right := by decide +kernel

private def box17503_4_gram854_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram853_left.bind (run row17503Orientation.signs 8 0x31909180931091a4905292a1903195a893a891a8a98591a4a94395434381a251215093a851a850a8a985954384a150a1a3814381a0818031))).map Grid.toRows)
private def box17503_4_gram854_run0 : Option (Grid 11) := box17503_4_gram854_run0Rows.map Grid.ofRows
private theorem box17503_4_gram854_run0_eq : (box17503_4_gram853_left.bind (run row17503Orientation.signs 8 0x31909180931091a4905292a1903195a893a891a8a98591a4a94395434381a251215093a851a850a8a985954384a150a1a3814381a0818031)) = box17503_4_gram854_run0 := by decide +kernel

private def box17503_4_gram854_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram854_run0.bind (run row17503Orientation.signs 8 0x31909180931091a4905292a1903195a893a891a8a98591a4a94395434381a251215093a851a850a8))).map Grid.toRows)
private def box17503_4_gram854_run8 : Option (Grid 11) := box17503_4_gram854_run8Rows.map Grid.ofRows
private theorem box17503_4_gram854_run8_eq : (box17503_4_gram854_run0.bind (run row17503Orientation.signs 8 0x31909180931091a4905292a1903195a893a891a8a98591a4a94395434381a251215093a851a850a8)) = box17503_4_gram854_run8 := by decide +kernel

private def box17503_4_gram854_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram854_run8.bind (run row17503Orientation.signs 8 0x31909180931091a4905292a1903195a893a891a8a98591a4))).map Grid.toRows)
private def box17503_4_gram854_run16 : Option (Grid 11) := box17503_4_gram854_run16Rows.map Grid.ofRows
private theorem box17503_4_gram854_run16_eq : (box17503_4_gram854_run8.bind (run row17503Orientation.signs 8 0x31909180931091a4905292a1903195a893a891a8a98591a4)) = box17503_4_gram854_run16 := by decide +kernel

private def box17503_4_gram854_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram854_run16.bind (run row17503Orientation.signs 4 0x31909180931091a4))).map Grid.toRows)
private def box17503_4_gram854_run24 : Option (Grid 11) := box17503_4_gram854_run24Rows.map Grid.ofRows
private theorem box17503_4_gram854_run24_eq : (box17503_4_gram854_run16.bind (run row17503Orientation.signs 4 0x31909180931091a4)) = box17503_4_gram854_run24 := by decide +kernel

private theorem box17503_4_gram854_run : box17503_4_gram853_left.bind (run row17503Orientation.signs 28 0x31909180931091a4905292a1903195a893a891a8a98591a4a94395434381a251215093a851a850a8a985954384a150a1a3814381a0818031) = box17503_4_gram854_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x31909180931091a4905292a1903195a893a891a8a98591a4a94395434381a251215093a851a850a8a985954384a150a1a3814381a0818031 box17503_4_gram854_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x31909180931091a4905292a1903195a893a891a8a98591a4a94395434381a251215093a851a850a8 box17503_4_gram854_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x31909180931091a4905292a1903195a893a891a8a98591a4 box17503_4_gram854_run16_eq (box17503_4_gram854_run24_eq)))

def box17503_4_gram854 : Tree 11 := .close 28 0x31909180931091a4905292a1903195a893a891a8a98591a4a94395434381a251215093a851a850a8a985954384a150a1a3814381a0818031
private theorem box17503_4_gram854_checked : box17503_4_gram854.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram853_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram854_run (by decide +kernel)

private def box17503_4_gram855_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram853_right.bind (run row17503Orientation.signs 8 0x931093a8905292a1a391903195a893a891a4a251a94191a850a8a985954350a14381a08184318031))).map Grid.toRows)
private def box17503_4_gram855_run0 : Option (Grid 11) := box17503_4_gram855_run0Rows.map Grid.ofRows
private theorem box17503_4_gram855_run0_eq : (box17503_4_gram853_right.bind (run row17503Orientation.signs 8 0x931093a8905292a1a391903195a893a891a4a251a94191a850a8a985954350a14381a08184318031)) = box17503_4_gram855_run0 := by decide +kernel

private def box17503_4_gram855_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram855_run0.bind (run row17503Orientation.signs 8 0x931093a8905292a1a391903195a893a891a4a251a94191a8))).map Grid.toRows)
private def box17503_4_gram855_run8 : Option (Grid 11) := box17503_4_gram855_run8Rows.map Grid.ofRows
private theorem box17503_4_gram855_run8_eq : (box17503_4_gram855_run0.bind (run row17503Orientation.signs 8 0x931093a8905292a1a391903195a893a891a4a251a94191a8)) = box17503_4_gram855_run8 := by decide +kernel

private def box17503_4_gram855_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram855_run8.bind (run row17503Orientation.signs 4 0x931093a8905292a1))).map Grid.toRows)
private def box17503_4_gram855_run16 : Option (Grid 11) := box17503_4_gram855_run16Rows.map Grid.ofRows
private theorem box17503_4_gram855_run16_eq : (box17503_4_gram855_run8.bind (run row17503Orientation.signs 4 0x931093a8905292a1)) = box17503_4_gram855_run16 := by decide +kernel

private theorem box17503_4_gram855_run : box17503_4_gram853_right.bind (run row17503Orientation.signs 20 0x931093a8905292a1a391903195a893a891a4a251a94191a850a8a985954350a14381a08184318031) = box17503_4_gram855_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x931093a8905292a1a391903195a893a891a4a251a94191a850a8a985954350a14381a08184318031 box17503_4_gram855_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x931093a8905292a1a391903195a893a891a4a251a94191a8 box17503_4_gram855_run8_eq (box17503_4_gram855_run16_eq))

def box17503_4_gram855 : Tree 11 := .close 20 0x931093a8905292a1a391903195a893a891a4a251a94191a850a8a985954350a14381a08184318031
private theorem box17503_4_gram855_checked : box17503_4_gram855.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram853_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram855_run (by decide +kernel)

def box17503_4_gram853 : Tree 11 := .split 7 0x93a854a1a94153a891a851a884a1 1 8 (183961682953278) box17503_4_gram854 box17503_4_gram855
private theorem box17503_4_gram853_checked : box17503_4_gram853.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram852_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram853_run box17503_4_gram853_left_eq box17503_4_gram853_right_eq box17503_4_gram854_checked box17503_4_gram855_checked

private def box17503_4_gram856_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram852_right.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a941918354a1a25193a853a851a884a1a941))).map Grid.toRows)
private def box17503_4_gram856_run0 : Option (Grid 11) := box17503_4_gram856_run0Rows.map Grid.ofRows
private theorem box17503_4_gram856_run0_eq : (box17503_4_gram852_right.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a941918354a1a25193a853a851a884a1a941)) = box17503_4_gram856_run0 := by decide +kernel

private def box17503_4_gram856_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram856_run0.bind (run row17503Orientation.signs 5 0x93a8a941918393a8a941))).map Grid.toRows)
private def box17503_4_gram856_run8 : Option (Grid 11) := box17503_4_gram856_run8Rows.map Grid.ofRows
private theorem box17503_4_gram856_run8_eq : (box17503_4_gram856_run0.bind (run row17503Orientation.signs 5 0x93a8a941918393a8a941)) = box17503_4_gram856_run8 := by decide +kernel

private theorem box17503_4_gram856_run : box17503_4_gram852_right.bind (run row17503Orientation.signs 13 0x93a8a941918393a8a941918354a1a25193a853a851a884a1a941) = box17503_4_gram856_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x93a8a941918393a8a941918354a1a25193a853a851a884a1a941 box17503_4_gram856_run0_eq (box17503_4_gram856_run8_eq)

private def box17503_4_gram856_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram856_run8 0 0 1 8 (183961682953278) false).map Grid.toRows)
private def box17503_4_gram856_left : Option (Grid 11) := box17503_4_gram856_leftRows.map Grid.ofRows
private theorem box17503_4_gram856_left_eq : splitChild? row17503Orientation.signs box17503_4_gram856_run8 0 0 1 8 (183961682953278) false = box17503_4_gram856_left := by decide +kernel

private def box17503_4_gram856_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram856_run8 0 0 1 8 (183961682953278) true).map Grid.toRows)
private def box17503_4_gram856_right : Option (Grid 11) := box17503_4_gram856_rightRows.map Grid.ofRows
private theorem box17503_4_gram856_right_eq : splitChild? row17503Orientation.signs box17503_4_gram856_run8 0 0 1 8 (183961682953278) true = box17503_4_gram856_right := by decide +kernel

private def box17503_4_gram857_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram856_left.bind (run row17503Orientation.signs 8 0x40988094905240a1a04140989285905282a095a8a2859285a9439543438182a093a853a850a884a1a381a08190318031))).map Grid.toRows)
private def box17503_4_gram857_run0 : Option (Grid 11) := box17503_4_gram857_run0Rows.map Grid.ofRows
private theorem box17503_4_gram857_run0_eq : (box17503_4_gram856_left.bind (run row17503Orientation.signs 8 0x40988094905240a1a04140989285905282a095a8a2859285a9439543438182a093a853a850a884a1a381a08190318031)) = box17503_4_gram857_run0 := by decide +kernel

private def box17503_4_gram857_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram857_run0.bind (run row17503Orientation.signs 8 0x40988094905240a1a04140989285905282a095a8a2859285a9439543438182a0))).map Grid.toRows)
private def box17503_4_gram857_run8 : Option (Grid 11) := box17503_4_gram857_run8Rows.map Grid.ofRows
private theorem box17503_4_gram857_run8_eq : (box17503_4_gram857_run0.bind (run row17503Orientation.signs 8 0x40988094905240a1a04140989285905282a095a8a2859285a9439543438182a0)) = box17503_4_gram857_run8 := by decide +kernel

private def box17503_4_gram857_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram857_run8.bind (run row17503Orientation.signs 8 0x40988094905240a1a041409892859052))).map Grid.toRows)
private def box17503_4_gram857_run16 : Option (Grid 11) := box17503_4_gram857_run16Rows.map Grid.ofRows
private theorem box17503_4_gram857_run16_eq : (box17503_4_gram857_run8.bind (run row17503Orientation.signs 8 0x40988094905240a1a041409892859052)) = box17503_4_gram857_run16 := by decide +kernel

private theorem box17503_4_gram857_run : box17503_4_gram856_left.bind (run row17503Orientation.signs 24 0x40988094905240a1a04140989285905282a095a8a2859285a9439543438182a093a853a850a884a1a381a08190318031) = box17503_4_gram857_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x40988094905240a1a04140989285905282a095a8a2859285a9439543438182a093a853a850a884a1a381a08190318031 box17503_4_gram857_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x40988094905240a1a04140989285905282a095a8a2859285a9439543438182a0 box17503_4_gram857_run8_eq (box17503_4_gram857_run16_eq))

def box17503_4_gram857 : Tree 11 := .close 24 0x40988094905240a1a04140989285905282a095a8a2859285a9439543438182a093a853a850a884a1a381a08190318031
private theorem box17503_4_gram857_checked : box17503_4_gram857.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram856_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram857_run (by decide +kernel)

private def box17503_4_gram858_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram856_right.bind (run row17503Orientation.signs 8 0x931093a8905292a1a3919381a251a941903121a09180913095a8a285905292a1a251a941a0419031215095a893a850984098829591a49183a943905292a1903195a893a8a98591a49183a9434381a251215095a893a851a850a8a985a943954384a150a1a3814381a0818031))).map Grid.toRows)
private def box17503_4_gram858_run0 : Option (Grid 11) := box17503_4_gram858_run0Rows.map Grid.ofRows
private theorem box17503_4_gram858_run0_eq : (box17503_4_gram856_right.bind (run row17503Orientation.signs 8 0x931093a8905292a1a3919381a251a941903121a09180913095a8a285905292a1a251a941a0419031215095a893a850984098829591a49183a943905292a1903195a893a8a98591a49183a9434381a251215095a893a851a850a8a985a943954384a150a1a3814381a0818031)) = box17503_4_gram858_run0 := by decide +kernel

private def box17503_4_gram858_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram858_run0.bind (run row17503Orientation.signs 8 0x931093a8905292a1a3919381a251a941903121a09180913095a8a285905292a1a251a941a0419031215095a893a850984098829591a49183a943905292a1903195a893a8a98591a49183a9434381a251215095a893a851a850a8a985))).map Grid.toRows)
private def box17503_4_gram858_run8 : Option (Grid 11) := box17503_4_gram858_run8Rows.map Grid.ofRows
private theorem box17503_4_gram858_run8_eq : (box17503_4_gram858_run0.bind (run row17503Orientation.signs 8 0x931093a8905292a1a3919381a251a941903121a09180913095a8a285905292a1a251a941a0419031215095a893a850984098829591a49183a943905292a1903195a893a8a98591a49183a9434381a251215095a893a851a850a8a985)) = box17503_4_gram858_run8 := by decide +kernel

private def box17503_4_gram858_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram858_run8.bind (run row17503Orientation.signs 8 0x931093a8905292a1a3919381a251a941903121a09180913095a8a285905292a1a251a941a0419031215095a893a850984098829591a49183a943905292a1903195a893a8a98591a49183a943))).map Grid.toRows)
private def box17503_4_gram858_run16 : Option (Grid 11) := box17503_4_gram858_run16Rows.map Grid.ofRows
private theorem box17503_4_gram858_run16_eq : (box17503_4_gram858_run8.bind (run row17503Orientation.signs 8 0x931093a8905292a1a3919381a251a941903121a09180913095a8a285905292a1a251a941a0419031215095a893a850984098829591a49183a943905292a1903195a893a8a98591a49183a943)) = box17503_4_gram858_run16 := by decide +kernel

private def box17503_4_gram858_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram858_run16.bind (run row17503Orientation.signs 8 0x931093a8905292a1a3919381a251a941903121a09180913095a8a285905292a1a251a941a0419031215095a893a850984098829591a49183a9439052))).map Grid.toRows)
private def box17503_4_gram858_run24 : Option (Grid 11) := box17503_4_gram858_run24Rows.map Grid.ofRows
private theorem box17503_4_gram858_run24_eq : (box17503_4_gram858_run16.bind (run row17503Orientation.signs 8 0x931093a8905292a1a3919381a251a941903121a09180913095a8a285905292a1a251a941a0419031215095a893a850984098829591a49183a9439052)) = box17503_4_gram858_run24 := by decide +kernel

private def box17503_4_gram858_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram858_run24.bind (run row17503Orientation.signs 8 0x931093a8905292a1a3919381a251a941903121a09180913095a8a285905292a1a251a941a0419031215095a8))).map Grid.toRows)
private def box17503_4_gram858_run32 : Option (Grid 11) := box17503_4_gram858_run32Rows.map Grid.ofRows
private theorem box17503_4_gram858_run32_eq : (box17503_4_gram858_run24.bind (run row17503Orientation.signs 8 0x931093a8905292a1a3919381a251a941903121a09180913095a8a285905292a1a251a941a0419031215095a8)) = box17503_4_gram858_run32 := by decide +kernel

private def box17503_4_gram858_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram858_run32.bind (run row17503Orientation.signs 8 0x931093a8905292a1a3919381a251a941903121a09180913095a8a285))).map Grid.toRows)
private def box17503_4_gram858_run40 : Option (Grid 11) := box17503_4_gram858_run40Rows.map Grid.ofRows
private theorem box17503_4_gram858_run40_eq : (box17503_4_gram858_run32.bind (run row17503Orientation.signs 8 0x931093a8905292a1a3919381a251a941903121a09180913095a8a285)) = box17503_4_gram858_run40 := by decide +kernel

private def box17503_4_gram858_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram858_run40.bind (run row17503Orientation.signs 6 0x931093a8905292a1a3919381))).map Grid.toRows)
private def box17503_4_gram858_run48 : Option (Grid 11) := box17503_4_gram858_run48Rows.map Grid.ofRows
private theorem box17503_4_gram858_run48_eq : (box17503_4_gram858_run40.bind (run row17503Orientation.signs 6 0x931093a8905292a1a3919381)) = box17503_4_gram858_run48 := by decide +kernel

private theorem box17503_4_gram858_run : box17503_4_gram856_right.bind (run row17503Orientation.signs 54 0x931093a8905292a1a3919381a251a941903121a09180913095a8a285905292a1a251a941a0419031215095a893a850984098829591a49183a943905292a1903195a893a8a98591a49183a9434381a251215095a893a851a850a8a985a943954384a150a1a3814381a0818031) = box17503_4_gram858_run48 :=
  run_from_eq row17503Orientation.signs 8 46 0x931093a8905292a1a3919381a251a941903121a09180913095a8a285905292a1a251a941a0419031215095a893a850984098829591a49183a943905292a1903195a893a8a98591a49183a9434381a251215095a893a851a850a8a985a943954384a150a1a3814381a0818031 box17503_4_gram858_run0_eq (run_from_eq row17503Orientation.signs 8 38 0x931093a8905292a1a3919381a251a941903121a09180913095a8a285905292a1a251a941a0419031215095a893a850984098829591a49183a943905292a1903195a893a8a98591a49183a9434381a251215095a893a851a850a8a985 box17503_4_gram858_run8_eq (run_from_eq row17503Orientation.signs 8 30 0x931093a8905292a1a3919381a251a941903121a09180913095a8a285905292a1a251a941a0419031215095a893a850984098829591a49183a943905292a1903195a893a8a98591a49183a943 box17503_4_gram858_run16_eq (run_from_eq row17503Orientation.signs 8 22 0x931093a8905292a1a3919381a251a941903121a09180913095a8a285905292a1a251a941a0419031215095a893a850984098829591a49183a9439052 box17503_4_gram858_run24_eq (run_from_eq row17503Orientation.signs 8 14 0x931093a8905292a1a3919381a251a941903121a09180913095a8a285905292a1a251a941a0419031215095a8 box17503_4_gram858_run32_eq (run_from_eq row17503Orientation.signs 8 6 0x931093a8905292a1a3919381a251a941903121a09180913095a8a285 box17503_4_gram858_run40_eq (box17503_4_gram858_run48_eq))))))

def box17503_4_gram858 : Tree 11 := .close 54 0x931093a8905292a1a3919381a251a941903121a09180913095a8a285905292a1a251a941a0419031215095a893a850984098829591a49183a943905292a1903195a893a8a98591a49183a9434381a251215095a893a851a850a8a985a943954384a150a1a3814381a0818031
private theorem box17503_4_gram858_checked : box17503_4_gram858.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram856_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram858_run (by decide +kernel)

def box17503_4_gram856 : Tree 11 := .split 13 0x93a8a941918393a8a941918354a1a25193a853a851a884a1a941 1 8 (183961682953278) box17503_4_gram857 box17503_4_gram858
private theorem box17503_4_gram856_checked : box17503_4_gram856.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram852_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram856_run box17503_4_gram856_left_eq box17503_4_gram856_right_eq box17503_4_gram857_checked box17503_4_gram858_checked

def box17503_4_gram852 : Tree 11 := .split 4 0x91a451a49381a371 8 10 (-55391853107821) box17503_4_gram853 box17503_4_gram856
private theorem box17503_4_gram852_checked : box17503_4_gram852.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram844_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram852_run box17503_4_gram852_left_eq box17503_4_gram852_right_eq box17503_4_gram853_checked box17503_4_gram856_checked

def box17503_4_gram844 : Tree 11 := .split 6 0x918393819183938191838431 1 10 (132287420100097) box17503_4_gram845 box17503_4_gram852
private theorem box17503_4_gram844_checked : box17503_4_gram844.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram830_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram844_run box17503_4_gram844_left_eq box17503_4_gram844_right_eq box17503_4_gram845_checked box17503_4_gram852_checked

def box17503_4_gram830 : Tree 11 := .split 0 0x0 1 8 (171556306646228) box17503_4_gram831 box17503_4_gram844
theorem box17503_4_gram830_checked : box17503_4_gram830.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram804_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram830_run box17503_4_gram830_left_eq box17503_4_gram830_right_eq box17503_4_gram831_checked box17503_4_gram844_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
