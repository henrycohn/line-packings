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
private def box17503_7_gram1023_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1022_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_7_gram1023_run0 : Option (Grid 11) := box17503_7_gram1023_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1023_run0_eq : (box17503_7_gram1022_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_7_gram1023_run0 := by decide +kernel

private theorem box17503_7_gram1023_run : box17503_7_gram1022_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_7_gram1023_run0 :=
  box17503_7_gram1023_run0_eq

private def box17503_7_gram1023_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1023_run0 0 0 1 10 (134299832650932) false).map Grid.toRows)
private def box17503_7_gram1023_left : Option (Grid 11) := box17503_7_gram1023_leftRows.map Grid.ofRows
private theorem box17503_7_gram1023_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1023_run0 0 0 1 10 (134299832650932) false = box17503_7_gram1023_left := by decide +kernel

private def box17503_7_gram1023_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1023_run0 0 0 1 10 (134299832650932) true).map Grid.toRows)
private def box17503_7_gram1023_right : Option (Grid 11) := box17503_7_gram1023_rightRows.map Grid.ofRows
private theorem box17503_7_gram1023_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1023_run0 0 0 1 10 (134299832650932) true = box17503_7_gram1023_right := by decide +kernel

private def box17503_7_gram1024_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1023_left.bind (run row17503Orientation.signs 2 0xa083a381))).map Grid.toRows)
private def box17503_7_gram1024_run0 : Option (Grid 11) := box17503_7_gram1024_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1024_run0_eq : (box17503_7_gram1023_left.bind (run row17503Orientation.signs 2 0xa083a381)) = box17503_7_gram1024_run0 := by decide +kernel

private theorem box17503_7_gram1024_run : box17503_7_gram1023_left.bind (run row17503Orientation.signs 2 0xa083a381) = box17503_7_gram1024_run0 :=
  box17503_7_gram1024_run0_eq

private def box17503_7_gram1024_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1024_run0 0 0 8 10 (-58271646482077) false).map Grid.toRows)
private def box17503_7_gram1024_left : Option (Grid 11) := box17503_7_gram1024_leftRows.map Grid.ofRows
private theorem box17503_7_gram1024_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1024_run0 0 0 8 10 (-58271646482077) false = box17503_7_gram1024_left := by decide +kernel

private def box17503_7_gram1024_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1024_run0 0 0 8 10 (-58271646482077) true).map Grid.toRows)
private def box17503_7_gram1024_right : Option (Grid 11) := box17503_7_gram1024_rightRows.map Grid.ofRows
private theorem box17503_7_gram1024_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1024_run0 0 0 8 10 (-58271646482077) true = box17503_7_gram1024_right := by decide +kernel

private def box17503_7_gram1025_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1024_left.bind (run row17503Orientation.signs 4 0x9041a25151a840a1))).map Grid.toRows)
private def box17503_7_gram1025_run0 : Option (Grid 11) := box17503_7_gram1025_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1025_run0_eq : (box17503_7_gram1024_left.bind (run row17503Orientation.signs 4 0x9041a25151a840a1)) = box17503_7_gram1025_run0 := by decide +kernel

private theorem box17503_7_gram1025_run : box17503_7_gram1024_left.bind (run row17503Orientation.signs 4 0x9041a25151a840a1) = box17503_7_gram1025_run0 :=
  box17503_7_gram1025_run0_eq

private def box17503_7_gram1025_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1025_run0 0 0 1 8 (160817496562848) false).map Grid.toRows)
private def box17503_7_gram1025_left : Option (Grid 11) := box17503_7_gram1025_leftRows.map Grid.ofRows
private theorem box17503_7_gram1025_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1025_run0 0 0 1 8 (160817496562848) false = box17503_7_gram1025_left := by decide +kernel

private def box17503_7_gram1025_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1025_run0 0 0 1 8 (160817496562848) true).map Grid.toRows)
private def box17503_7_gram1025_right : Option (Grid 11) := box17503_7_gram1025_rightRows.map Grid.ofRows
private theorem box17503_7_gram1025_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1025_run0 0 0 1 8 (160817496562848) true = box17503_7_gram1025_right := by decide +kernel

private def box17503_7_gram1026_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1025_left.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a053a851a850a89184918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_7_gram1026_run0 : Option (Grid 11) := box17503_7_gram1026_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1026_run0_eq : (box17503_7_gram1025_left.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a053a851a850a89184918384a1a3819381a0818031)) = box17503_7_gram1026_run0 := by decide +kernel

private def box17503_7_gram1026_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1026_run0.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a053a851a8))).map Grid.toRows)
private def box17503_7_gram1026_run8 : Option (Grid 11) := box17503_7_gram1026_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1026_run8_eq : (box17503_7_gram1026_run0.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a053a851a8)) = box17503_7_gram1026_run8 := by decide +kernel

private def box17503_7_gram1026_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1026_run8.bind (run row17503Orientation.signs 3 0x809490529285))).map Grid.toRows)
private def box17503_7_gram1026_run16 : Option (Grid 11) := box17503_7_gram1026_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1026_run16_eq : (box17503_7_gram1026_run8.bind (run row17503Orientation.signs 3 0x809490529285)) = box17503_7_gram1026_run16 := by decide +kernel

private theorem box17503_7_gram1026_run : box17503_7_gram1025_left.bind (run row17503Orientation.signs 19 0x809490529285954354a193814381408182a053a851a850a89184918384a1a3819381a0818031) = box17503_7_gram1026_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x809490529285954354a193814381408182a053a851a850a89184918384a1a3819381a0818031 box17503_7_gram1026_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x809490529285954354a193814381408182a053a851a8 box17503_7_gram1026_run8_eq (box17503_7_gram1026_run16_eq))

def box17503_7_gram1026 : Tree 11 := .close 19 0x809490529285954354a193814381408182a053a851a850a89184918384a1a3819381a0818031
private theorem box17503_7_gram1026_checked : box17503_7_gram1026.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1025_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1026_run (by decide +kernel)

private def box17503_7_gram1027_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1025_right.bind (run row17503Orientation.signs 8 0x4098905292859543938182a0a28554a14381408182a053a851a850a89184918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_7_gram1027_run0 : Option (Grid 11) := box17503_7_gram1027_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1027_run0_eq : (box17503_7_gram1025_right.bind (run row17503Orientation.signs 8 0x4098905292859543938182a0a28554a14381408182a053a851a850a89184918384a1a3819381a0818031)) = box17503_7_gram1027_run0 := by decide +kernel

private def box17503_7_gram1027_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1027_run0.bind (run row17503Orientation.signs 8 0x4098905292859543938182a0a28554a14381408182a053a851a8))).map Grid.toRows)
private def box17503_7_gram1027_run8 : Option (Grid 11) := box17503_7_gram1027_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1027_run8_eq : (box17503_7_gram1027_run0.bind (run row17503Orientation.signs 8 0x4098905292859543938182a0a28554a14381408182a053a851a8)) = box17503_7_gram1027_run8 := by decide +kernel

private def box17503_7_gram1027_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1027_run8.bind (run row17503Orientation.signs 5 0x40989052928595439381))).map Grid.toRows)
private def box17503_7_gram1027_run16 : Option (Grid 11) := box17503_7_gram1027_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1027_run16_eq : (box17503_7_gram1027_run8.bind (run row17503Orientation.signs 5 0x40989052928595439381)) = box17503_7_gram1027_run16 := by decide +kernel

private theorem box17503_7_gram1027_run : box17503_7_gram1025_right.bind (run row17503Orientation.signs 21 0x4098905292859543938182a0a28554a14381408182a053a851a850a89184918384a1a3819381a0818031) = box17503_7_gram1027_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x4098905292859543938182a0a28554a14381408182a053a851a850a89184918384a1a3819381a0818031 box17503_7_gram1027_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x4098905292859543938182a0a28554a14381408182a053a851a8 box17503_7_gram1027_run8_eq (box17503_7_gram1027_run16_eq))

def box17503_7_gram1027 : Tree 11 := .close 21 0x4098905292859543938182a0a28554a14381408182a053a851a850a89184918384a1a3819381a0818031
private theorem box17503_7_gram1027_checked : box17503_7_gram1027.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1025_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1027_run (by decide +kernel)

def box17503_7_gram1025 : Tree 11 := .split 4 0x9041a25151a840a1 1 8 (160817496562848) box17503_7_gram1026 box17503_7_gram1027
private theorem box17503_7_gram1025_checked : box17503_7_gram1025.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1024_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1025_run box17503_7_gram1025_left_eq box17503_7_gram1025_right_eq box17503_7_gram1026_checked box17503_7_gram1027_checked

private def box17503_7_gram1028_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1024_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a087a575a1a25175a851a887a3a381a081))).map Grid.toRows)
private def box17503_7_gram1028_run0 : Option (Grid 11) := box17503_7_gram1028_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1028_run0_eq : (box17503_7_gram1024_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a087a575a1a25175a851a887a3a381a081)) = box17503_7_gram1028_run0 := by decide +kernel

private def box17503_7_gram1028_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1028_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_7_gram1028_run8 : Option (Grid 11) := box17503_7_gram1028_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1028_run8_eq : (box17503_7_gram1028_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0)) = box17503_7_gram1028_run8 := by decide +kernel

private def box17503_7_gram1028_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1028_run8.bind (run row17503Orientation.signs 2 0xa28582a0))).map Grid.toRows)
private def box17503_7_gram1028_run16 : Option (Grid 11) := box17503_7_gram1028_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1028_run16_eq : (box17503_7_gram1028_run8.bind (run row17503Orientation.signs 2 0xa28582a0)) = box17503_7_gram1028_run16 := by decide +kernel

private theorem box17503_7_gram1028_run : box17503_7_gram1024_right.bind (run row17503Orientation.signs 18 0xa28582a0a28582a0a28582a0a28582a0a28582a087a575a1a25175a851a887a3a381a081) = box17503_7_gram1028_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa28582a0a28582a0a28582a0a28582a0a28582a087a575a1a25175a851a887a3a381a081 box17503_7_gram1028_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa28582a0a28582a0a28582a0a28582a0a28582a0 box17503_7_gram1028_run8_eq (box17503_7_gram1028_run16_eq))

private def box17503_7_gram1028_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1028_run16 0 0 1 8 (160817496562848) false).map Grid.toRows)
private def box17503_7_gram1028_left : Option (Grid 11) := box17503_7_gram1028_leftRows.map Grid.ofRows
private theorem box17503_7_gram1028_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1028_run16 0 0 1 8 (160817496562848) false = box17503_7_gram1028_left := by decide +kernel

private def box17503_7_gram1028_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1028_run16 0 0 1 8 (160817496562848) true).map Grid.toRows)
private def box17503_7_gram1028_right : Option (Grid 11) := box17503_7_gram1028_rightRows.map Grid.ofRows
private theorem box17503_7_gram1028_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1028_run16 0 0 1 8 (160817496562848) true = box17503_7_gram1028_right := by decide +kernel

private def box17503_7_gram1029_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1028_left.bind (run row17503Orientation.signs 8 0x92769285954354a1978193814381725182a021a075a853a851a8a2859184918387a184a1a381a081803182a0))).map Grid.toRows)
private def box17503_7_gram1029_run0 : Option (Grid 11) := box17503_7_gram1029_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1029_run0_eq : (box17503_7_gram1028_left.bind (run row17503Orientation.signs 8 0x92769285954354a1978193814381725182a021a075a853a851a8a2859184918387a184a1a381a081803182a0)) = box17503_7_gram1029_run0 := by decide +kernel

private def box17503_7_gram1029_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1029_run0.bind (run row17503Orientation.signs 8 0x92769285954354a1978193814381725182a021a075a853a851a8a285))).map Grid.toRows)
private def box17503_7_gram1029_run8 : Option (Grid 11) := box17503_7_gram1029_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1029_run8_eq : (box17503_7_gram1029_run0.bind (run row17503Orientation.signs 8 0x92769285954354a1978193814381725182a021a075a853a851a8a285)) = box17503_7_gram1029_run8 := by decide +kernel

private def box17503_7_gram1029_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1029_run8.bind (run row17503Orientation.signs 6 0x92769285954354a197819381))).map Grid.toRows)
private def box17503_7_gram1029_run16 : Option (Grid 11) := box17503_7_gram1029_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1029_run16_eq : (box17503_7_gram1029_run8.bind (run row17503Orientation.signs 6 0x92769285954354a197819381)) = box17503_7_gram1029_run16 := by decide +kernel

private theorem box17503_7_gram1029_run : box17503_7_gram1028_left.bind (run row17503Orientation.signs 22 0x92769285954354a1978193814381725182a021a075a853a851a8a2859184918387a184a1a381a081803182a0) = box17503_7_gram1029_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x92769285954354a1978193814381725182a021a075a853a851a8a2859184918387a184a1a381a081803182a0 box17503_7_gram1029_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x92769285954354a1978193814381725182a021a075a853a851a8a285 box17503_7_gram1029_run8_eq (box17503_7_gram1029_run16_eq))

def box17503_7_gram1029 : Tree 11 := .close 22 0x92769285954354a1978193814381725182a021a075a853a851a8a2859184918387a184a1a381a081803182a0
private theorem box17503_7_gram1029_checked : box17503_7_gram1029.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1028_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1029_run (by decide +kernel)

private def box17503_7_gram1030_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1028_right.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a053a851a850a8a2859184918384a1a381a081803182a0))).map Grid.toRows)
private def box17503_7_gram1030_run0 : Option (Grid 11) := box17503_7_gram1030_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1030_run0_eq : (box17503_7_gram1028_right.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a053a851a850a8a2859184918384a1a381a081803182a0)) = box17503_7_gram1030_run0 := by decide +kernel

private def box17503_7_gram1030_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1030_run0.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a053a851a850a8))).map Grid.toRows)
private def box17503_7_gram1030_run8 : Option (Grid 11) := box17503_7_gram1030_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1030_run8_eq : (box17503_7_gram1030_run0.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a053a851a850a8)) = box17503_7_gram1030_run8 := by decide +kernel

private def box17503_7_gram1030_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1030_run8.bind (run row17503Orientation.signs 4 0x8094905292859543))).map Grid.toRows)
private def box17503_7_gram1030_run16 : Option (Grid 11) := box17503_7_gram1030_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1030_run16_eq : (box17503_7_gram1030_run8.bind (run row17503Orientation.signs 4 0x8094905292859543)) = box17503_7_gram1030_run16 := by decide +kernel

private theorem box17503_7_gram1030_run : box17503_7_gram1028_right.bind (run row17503Orientation.signs 20 0x809490529285954354a193814381408182a053a851a850a8a2859184918384a1a381a081803182a0) = box17503_7_gram1030_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x809490529285954354a193814381408182a053a851a850a8a2859184918384a1a381a081803182a0 box17503_7_gram1030_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x809490529285954354a193814381408182a053a851a850a8 box17503_7_gram1030_run8_eq (box17503_7_gram1030_run16_eq))

def box17503_7_gram1030 : Tree 11 := .close 20 0x809490529285954354a193814381408182a053a851a850a8a2859184918384a1a381a081803182a0
private theorem box17503_7_gram1030_checked : box17503_7_gram1030.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1028_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1030_run (by decide +kernel)

def box17503_7_gram1028 : Tree 11 := .split 18 0xa28582a0a28582a0a28582a0a28582a0a28582a087a575a1a25175a851a887a3a381a081 1 8 (160817496562848) box17503_7_gram1029 box17503_7_gram1030
private theorem box17503_7_gram1028_checked : box17503_7_gram1028.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1024_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1028_run box17503_7_gram1028_left_eq box17503_7_gram1028_right_eq box17503_7_gram1029_checked box17503_7_gram1030_checked

def box17503_7_gram1024 : Tree 11 := .split 2 0xa083a381 8 10 (-58271646482077) box17503_7_gram1025 box17503_7_gram1028
private theorem box17503_7_gram1024_checked : box17503_7_gram1024.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1023_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1024_run box17503_7_gram1024_left_eq box17503_7_gram1024_right_eq box17503_7_gram1025_checked box17503_7_gram1028_checked

private def box17503_7_gram1031_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1023_right.bind (run row17503Orientation.signs 3 0x9031938191a4))).map Grid.toRows)
private def box17503_7_gram1031_run0 : Option (Grid 11) := box17503_7_gram1031_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1031_run0_eq : (box17503_7_gram1023_right.bind (run row17503Orientation.signs 3 0x9031938191a4)) = box17503_7_gram1031_run0 := by decide +kernel

private theorem box17503_7_gram1031_run : box17503_7_gram1023_right.bind (run row17503Orientation.signs 3 0x9031938191a4) = box17503_7_gram1031_run0 :=
  box17503_7_gram1031_run0_eq

private def box17503_7_gram1031_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1031_run0 0 0 8 10 (-58271646482077) false).map Grid.toRows)
private def box17503_7_gram1031_left : Option (Grid 11) := box17503_7_gram1031_leftRows.map Grid.ofRows
private theorem box17503_7_gram1031_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1031_run0 0 0 8 10 (-58271646482077) false = box17503_7_gram1031_left := by decide +kernel

private def box17503_7_gram1031_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1031_run0 0 0 8 10 (-58271646482077) true).map Grid.toRows)
private def box17503_7_gram1031_right : Option (Grid 11) := box17503_7_gram1031_rightRows.map Grid.ofRows
private theorem box17503_7_gram1031_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1031_run0 0 0 8 10 (-58271646482077) true = box17503_7_gram1031_right := by decide +kernel

private def box17503_7_gram1032_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1031_left.bind (run row17503Orientation.signs 2 0xa25151a8))).map Grid.toRows)
private def box17503_7_gram1032_run0 : Option (Grid 11) := box17503_7_gram1032_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1032_run0_eq : (box17503_7_gram1031_left.bind (run row17503Orientation.signs 2 0xa25151a8)) = box17503_7_gram1032_run0 := by decide +kernel

private theorem box17503_7_gram1032_run : box17503_7_gram1031_left.bind (run row17503Orientation.signs 2 0xa25151a8) = box17503_7_gram1032_run0 :=
  box17503_7_gram1032_run0_eq

private def box17503_7_gram1032_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1032_run0 0 0 1 8 (160817496562848) false).map Grid.toRows)
private def box17503_7_gram1032_left : Option (Grid 11) := box17503_7_gram1032_leftRows.map Grid.ofRows
private theorem box17503_7_gram1032_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1032_run0 0 0 1 8 (160817496562848) false = box17503_7_gram1032_left := by decide +kernel

private def box17503_7_gram1032_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1032_run0 0 0 1 8 (160817496562848) true).map Grid.toRows)
private def box17503_7_gram1032_right : Option (Grid 11) := box17503_7_gram1032_rightRows.map Grid.ofRows
private theorem box17503_7_gram1032_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1032_run0 0 0 1 8 (160817496562848) true = box17503_7_gram1032_right := by decide +kernel

private def box17503_7_gram1033_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1032_left.bind (run row17503Orientation.signs 8 0x80949052928582a0a285954354a14381408182a053a851a850a884a1a3819381a0818031))).map Grid.toRows)
private def box17503_7_gram1033_run0 : Option (Grid 11) := box17503_7_gram1033_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1033_run0_eq : (box17503_7_gram1032_left.bind (run row17503Orientation.signs 8 0x80949052928582a0a285954354a14381408182a053a851a850a884a1a3819381a0818031)) = box17503_7_gram1033_run0 := by decide +kernel

private def box17503_7_gram1033_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1033_run0.bind (run row17503Orientation.signs 8 0x80949052928582a0a285954354a14381408182a0))).map Grid.toRows)
private def box17503_7_gram1033_run8 : Option (Grid 11) := box17503_7_gram1033_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1033_run8_eq : (box17503_7_gram1033_run0.bind (run row17503Orientation.signs 8 0x80949052928582a0a285954354a14381408182a0)) = box17503_7_gram1033_run8 := by decide +kernel

private def box17503_7_gram1033_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1033_run8.bind (run row17503Orientation.signs 2 0x80949052))).map Grid.toRows)
private def box17503_7_gram1033_run16 : Option (Grid 11) := box17503_7_gram1033_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1033_run16_eq : (box17503_7_gram1033_run8.bind (run row17503Orientation.signs 2 0x80949052)) = box17503_7_gram1033_run16 := by decide +kernel

private theorem box17503_7_gram1033_run : box17503_7_gram1032_left.bind (run row17503Orientation.signs 18 0x80949052928582a0a285954354a14381408182a053a851a850a884a1a3819381a0818031) = box17503_7_gram1033_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x80949052928582a0a285954354a14381408182a053a851a850a884a1a3819381a0818031 box17503_7_gram1033_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x80949052928582a0a285954354a14381408182a0 box17503_7_gram1033_run8_eq (box17503_7_gram1033_run16_eq))

def box17503_7_gram1033 : Tree 11 := .close 18 0x80949052928582a0a285954354a14381408182a053a851a850a884a1a3819381a0818031
private theorem box17503_7_gram1033_checked : box17503_7_gram1033.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1032_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1033_run (by decide +kernel)

private def box17503_7_gram1034_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1032_right.bind (run row17503Orientation.signs 8 0x2084825454a342a342934081a341804184904310321093a8429840988295905221a095a8a2859285a94382a095a893a8a285a943954354a19381438182a053a891a850a884a140a1a981a381a0818031))).map Grid.toRows)
private def box17503_7_gram1034_run0 : Option (Grid 11) := box17503_7_gram1034_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1034_run0_eq : (box17503_7_gram1032_right.bind (run row17503Orientation.signs 8 0x2084825454a342a342934081a341804184904310321093a8429840988295905221a095a8a2859285a94382a095a893a8a285a943954354a19381438182a053a891a850a884a140a1a981a381a0818031)) = box17503_7_gram1034_run0 := by decide +kernel

private def box17503_7_gram1034_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1034_run0.bind (run row17503Orientation.signs 8 0x2084825454a342a342934081a341804184904310321093a8429840988295905221a095a8a2859285a94382a095a893a8a285a943954354a19381438182a053a8))).map Grid.toRows)
private def box17503_7_gram1034_run8 : Option (Grid 11) := box17503_7_gram1034_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1034_run8_eq : (box17503_7_gram1034_run0.bind (run row17503Orientation.signs 8 0x2084825454a342a342934081a341804184904310321093a8429840988295905221a095a8a2859285a94382a095a893a8a285a943954354a19381438182a053a8)) = box17503_7_gram1034_run8 := by decide +kernel

private def box17503_7_gram1034_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1034_run8.bind (run row17503Orientation.signs 8 0x2084825454a342a342934081a341804184904310321093a8429840988295905221a095a8a2859285a94382a095a893a8))).map Grid.toRows)
private def box17503_7_gram1034_run16 : Option (Grid 11) := box17503_7_gram1034_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1034_run16_eq : (box17503_7_gram1034_run8.bind (run row17503Orientation.signs 8 0x2084825454a342a342934081a341804184904310321093a8429840988295905221a095a8a2859285a94382a095a893a8)) = box17503_7_gram1034_run16 := by decide +kernel

private def box17503_7_gram1034_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1034_run16.bind (run row17503Orientation.signs 8 0x2084825454a342a342934081a341804184904310321093a84298409882959052))).map Grid.toRows)
private def box17503_7_gram1034_run24 : Option (Grid 11) := box17503_7_gram1034_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1034_run24_eq : (box17503_7_gram1034_run16.bind (run row17503Orientation.signs 8 0x2084825454a342a342934081a341804184904310321093a84298409882959052)) = box17503_7_gram1034_run24 := by decide +kernel

private def box17503_7_gram1034_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1034_run24.bind (run row17503Orientation.signs 8 0x2084825454a342a342934081a3418041))).map Grid.toRows)
private def box17503_7_gram1034_run32 : Option (Grid 11) := box17503_7_gram1034_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1034_run32_eq : (box17503_7_gram1034_run24.bind (run row17503Orientation.signs 8 0x2084825454a342a342934081a3418041)) = box17503_7_gram1034_run32 := by decide +kernel

private theorem box17503_7_gram1034_run : box17503_7_gram1032_right.bind (run row17503Orientation.signs 40 0x2084825454a342a342934081a341804184904310321093a8429840988295905221a095a8a2859285a94382a095a893a8a285a943954354a19381438182a053a891a850a884a140a1a981a381a0818031) = box17503_7_gram1034_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x2084825454a342a342934081a341804184904310321093a8429840988295905221a095a8a2859285a94382a095a893a8a285a943954354a19381438182a053a891a850a884a140a1a981a381a0818031 box17503_7_gram1034_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x2084825454a342a342934081a341804184904310321093a8429840988295905221a095a8a2859285a94382a095a893a8a285a943954354a19381438182a053a8 box17503_7_gram1034_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x2084825454a342a342934081a341804184904310321093a8429840988295905221a095a8a2859285a94382a095a893a8 box17503_7_gram1034_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x2084825454a342a342934081a341804184904310321093a84298409882959052 box17503_7_gram1034_run24_eq (box17503_7_gram1034_run32_eq))))

def box17503_7_gram1034 : Tree 11 := .close 40 0x2084825454a342a342934081a341804184904310321093a8429840988295905221a095a8a2859285a94382a095a893a8a285a943954354a19381438182a053a891a850a884a140a1a981a381a0818031
private theorem box17503_7_gram1034_checked : box17503_7_gram1034.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1032_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1034_run (by decide +kernel)

def box17503_7_gram1032 : Tree 11 := .split 2 0xa25151a8 1 8 (160817496562848) box17503_7_gram1033 box17503_7_gram1034
private theorem box17503_7_gram1032_checked : box17503_7_gram1032.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1031_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1032_run box17503_7_gram1032_left_eq box17503_7_gram1032_right_eq box17503_7_gram1033_checked box17503_7_gram1034_checked

private def box17503_7_gram1035_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1031_right.bind (run row17503Orientation.signs 2 0xa25151a8))).map Grid.toRows)
private def box17503_7_gram1035_run0 : Option (Grid 11) := box17503_7_gram1035_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1035_run0_eq : (box17503_7_gram1031_right.bind (run row17503Orientation.signs 2 0xa25151a8)) = box17503_7_gram1035_run0 := by decide +kernel

private theorem box17503_7_gram1035_run : box17503_7_gram1031_right.bind (run row17503Orientation.signs 2 0xa25151a8) = box17503_7_gram1035_run0 :=
  box17503_7_gram1035_run0_eq

private def box17503_7_gram1035_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1035_run0 0 0 1 8 (160817496562848) false).map Grid.toRows)
private def box17503_7_gram1035_left : Option (Grid 11) := box17503_7_gram1035_leftRows.map Grid.ofRows
private theorem box17503_7_gram1035_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1035_run0 0 0 1 8 (160817496562848) false = box17503_7_gram1035_left := by decide +kernel

private def box17503_7_gram1035_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1035_run0 0 0 1 8 (160817496562848) true).map Grid.toRows)
private def box17503_7_gram1035_right : Option (Grid 11) := box17503_7_gram1035_rightRows.map Grid.ofRows
private theorem box17503_7_gram1035_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1035_run0 0 0 1 8 (160817496562848) true = box17503_7_gram1035_right := by decide +kernel

private def box17503_7_gram1036_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1035_left.bind (run row17503Orientation.signs 8 0x8410409890529285954354a19381438182a053a851a850a89184918384a1a381a08140818031))).map Grid.toRows)
private def box17503_7_gram1036_run0 : Option (Grid 11) := box17503_7_gram1036_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1036_run0_eq : (box17503_7_gram1035_left.bind (run row17503Orientation.signs 8 0x8410409890529285954354a19381438182a053a851a850a89184918384a1a381a08140818031)) = box17503_7_gram1036_run0 := by decide +kernel

private def box17503_7_gram1036_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1036_run0.bind (run row17503Orientation.signs 8 0x8410409890529285954354a19381438182a053a851a8))).map Grid.toRows)
private def box17503_7_gram1036_run8 : Option (Grid 11) := box17503_7_gram1036_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1036_run8_eq : (box17503_7_gram1036_run0.bind (run row17503Orientation.signs 8 0x8410409890529285954354a19381438182a053a851a8)) = box17503_7_gram1036_run8 := by decide +kernel

private def box17503_7_gram1036_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1036_run8.bind (run row17503Orientation.signs 3 0x841040989052))).map Grid.toRows)
private def box17503_7_gram1036_run16 : Option (Grid 11) := box17503_7_gram1036_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1036_run16_eq : (box17503_7_gram1036_run8.bind (run row17503Orientation.signs 3 0x841040989052)) = box17503_7_gram1036_run16 := by decide +kernel

private theorem box17503_7_gram1036_run : box17503_7_gram1035_left.bind (run row17503Orientation.signs 19 0x8410409890529285954354a19381438182a053a851a850a89184918384a1a381a08140818031) = box17503_7_gram1036_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x8410409890529285954354a19381438182a053a851a850a89184918384a1a381a08140818031 box17503_7_gram1036_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x8410409890529285954354a19381438182a053a851a8 box17503_7_gram1036_run8_eq (box17503_7_gram1036_run16_eq))

def box17503_7_gram1036 : Tree 11 := .close 19 0x8410409890529285954354a19381438182a053a851a850a89184918384a1a381a08140818031
private theorem box17503_7_gram1036_checked : box17503_7_gram1036.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1035_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1036_run (by decide +kernel)

private def box17503_7_gram1037_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1035_right.bind (run row17503Orientation.signs 8 0x80949052928582a095a8a285a943954354a1938143814081a94182a053a851a850a89184918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_7_gram1037_run0 : Option (Grid 11) := box17503_7_gram1037_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1037_run0_eq : (box17503_7_gram1035_right.bind (run row17503Orientation.signs 8 0x80949052928582a095a8a285a943954354a1938143814081a94182a053a851a850a89184918384a1a3819381a0818031)) = box17503_7_gram1037_run0 := by decide +kernel

private def box17503_7_gram1037_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1037_run0.bind (run row17503Orientation.signs 8 0x80949052928582a095a8a285a943954354a1938143814081a94182a053a851a8))).map Grid.toRows)
private def box17503_7_gram1037_run8 : Option (Grid 11) := box17503_7_gram1037_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1037_run8_eq : (box17503_7_gram1037_run0.bind (run row17503Orientation.signs 8 0x80949052928582a095a8a285a943954354a1938143814081a94182a053a851a8)) = box17503_7_gram1037_run8 := by decide +kernel

private def box17503_7_gram1037_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1037_run8.bind (run row17503Orientation.signs 8 0x80949052928582a095a8a285a9439543))).map Grid.toRows)
private def box17503_7_gram1037_run16 : Option (Grid 11) := box17503_7_gram1037_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1037_run16_eq : (box17503_7_gram1037_run8.bind (run row17503Orientation.signs 8 0x80949052928582a095a8a285a9439543)) = box17503_7_gram1037_run16 := by decide +kernel

private theorem box17503_7_gram1037_run : box17503_7_gram1035_right.bind (run row17503Orientation.signs 24 0x80949052928582a095a8a285a943954354a1938143814081a94182a053a851a850a89184918384a1a3819381a0818031) = box17503_7_gram1037_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x80949052928582a095a8a285a943954354a1938143814081a94182a053a851a850a89184918384a1a3819381a0818031 box17503_7_gram1037_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x80949052928582a095a8a285a943954354a1938143814081a94182a053a851a8 box17503_7_gram1037_run8_eq (box17503_7_gram1037_run16_eq))

def box17503_7_gram1037 : Tree 11 := .close 24 0x80949052928582a095a8a285a943954354a1938143814081a94182a053a851a850a89184918384a1a3819381a0818031
private theorem box17503_7_gram1037_checked : box17503_7_gram1037.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1035_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1037_run (by decide +kernel)

def box17503_7_gram1035 : Tree 11 := .split 2 0xa25151a8 1 8 (160817496562848) box17503_7_gram1036 box17503_7_gram1037
private theorem box17503_7_gram1035_checked : box17503_7_gram1035.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1031_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1035_run box17503_7_gram1035_left_eq box17503_7_gram1035_right_eq box17503_7_gram1036_checked box17503_7_gram1037_checked

def box17503_7_gram1031 : Tree 11 := .split 3 0x9031938191a4 8 10 (-58271646482077) box17503_7_gram1032 box17503_7_gram1035
private theorem box17503_7_gram1031_checked : box17503_7_gram1031.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1023_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1031_run box17503_7_gram1031_left_eq box17503_7_gram1031_right_eq box17503_7_gram1032_checked box17503_7_gram1035_checked

def box17503_7_gram1023 : Tree 11 := .split 1 0x8031 1 10 (134299832650932) box17503_7_gram1024 box17503_7_gram1031
theorem box17503_7_gram1023_checked : box17503_7_gram1023.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1022_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1023_run box17503_7_gram1023_left_eq box17503_7_gram1023_right_eq box17503_7_gram1024_checked box17503_7_gram1031_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
