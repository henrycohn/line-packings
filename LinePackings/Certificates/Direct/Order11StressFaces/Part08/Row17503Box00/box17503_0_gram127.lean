module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.Bounds

/-! # Gram checks for row 17503 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_0_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram126_left.bind (run row17503Orientation.signs 2 0x40314381))).map Grid.toRows)
private def box17503_0_gram127_run0 : Option (Grid 11) := box17503_0_gram127_run0Rows.map Grid.ofRows
private theorem box17503_0_gram127_run0_eq : (box17503_0_gram126_left.bind (run row17503Orientation.signs 2 0x40314381)) = box17503_0_gram127_run0 := by decide +kernel

private theorem box17503_0_gram127_run : box17503_0_gram126_left.bind (run row17503Orientation.signs 2 0x40314381) = box17503_0_gram127_run0 :=
  box17503_0_gram127_run0_eq

private def box17503_0_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram127_run0 0 0 1 10 (64583784694397) false).map Grid.toRows)
private def box17503_0_gram127_left : Option (Grid 11) := box17503_0_gram127_leftRows.map Grid.ofRows
private theorem box17503_0_gram127_left_eq : splitChild? row17503Orientation.signs box17503_0_gram127_run0 0 0 1 10 (64583784694397) false = box17503_0_gram127_left := by decide +kernel

private def box17503_0_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram127_run0 0 0 1 10 (64583784694397) true).map Grid.toRows)
private def box17503_0_gram127_right : Option (Grid 11) := box17503_0_gram127_rightRows.map Grid.ofRows
private theorem box17503_0_gram127_right_eq : splitChild? row17503Orientation.signs box17503_0_gram127_run0 0 0 1 10 (64583784694397) true = box17503_0_gram127_right := by decide +kernel

private theorem box17503_0_gram128_run : box17503_0_gram127_left.bind (run row17503Orientation.signs 0 0x0) = box17503_0_gram127_left :=
  run_from_zero row17503Orientation.signs 0 box17503_0_gram127_left

private def box17503_0_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram127_left 0 0 8 10 (-116609310415178) false).map Grid.toRows)
private def box17503_0_gram128_left : Option (Grid 11) := box17503_0_gram128_leftRows.map Grid.ofRows
private theorem box17503_0_gram128_left_eq : splitChild? row17503Orientation.signs box17503_0_gram127_left 0 0 8 10 (-116609310415178) false = box17503_0_gram128_left := by decide +kernel

private def box17503_0_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram127_left 0 0 8 10 (-116609310415178) true).map Grid.toRows)
private def box17503_0_gram128_right : Option (Grid 11) := box17503_0_gram128_rightRows.map Grid.ofRows
private theorem box17503_0_gram128_right_eq : splitChild? row17503Orientation.signs box17503_0_gram127_left 0 0 8 10 (-116609310415178) true = box17503_0_gram128_right := by decide +kernel

private def box17503_0_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram128_left.bind (run row17503Orientation.signs 6 0xa041408175a853a882a584a1))).map Grid.toRows)
private def box17503_0_gram129_run0 : Option (Grid 11) := box17503_0_gram129_run0Rows.map Grid.ofRows
private theorem box17503_0_gram129_run0_eq : (box17503_0_gram128_left.bind (run row17503Orientation.signs 6 0xa041408175a853a882a584a1)) = box17503_0_gram129_run0 := by decide +kernel

private theorem box17503_0_gram129_run : box17503_0_gram128_left.bind (run row17503Orientation.signs 6 0xa041408175a853a882a584a1) = box17503_0_gram129_run0 :=
  box17503_0_gram129_run0_eq

private def box17503_0_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram129_run0 0 0 1 8 (119229662738392) false).map Grid.toRows)
private def box17503_0_gram129_left : Option (Grid 11) := box17503_0_gram129_leftRows.map Grid.ofRows
private theorem box17503_0_gram129_left_eq : splitChild? row17503Orientation.signs box17503_0_gram129_run0 0 0 1 8 (119229662738392) false = box17503_0_gram129_left := by decide +kernel

private def box17503_0_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram129_run0 0 0 1 8 (119229662738392) true).map Grid.toRows)
private def box17503_0_gram129_right : Option (Grid 11) := box17503_0_gram129_rightRows.map Grid.ofRows
private theorem box17503_0_gram129_right_eq : splitChild? row17503Orientation.signs box17503_0_gram129_run0 0 0 1 8 (119229662738392) true = box17503_0_gram129_right := by decide +kernel

private def box17503_0_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram129_left.bind (run row17503Orientation.signs 2 0x817387a1))).map Grid.toRows)
private def box17503_0_gram130_run0 : Option (Grid 11) := box17503_0_gram130_run0Rows.map Grid.ofRows
private theorem box17503_0_gram130_run0_eq : (box17503_0_gram129_left.bind (run row17503Orientation.signs 2 0x817387a1)) = box17503_0_gram130_run0 := by decide +kernel

private theorem box17503_0_gram130_run : box17503_0_gram129_left.bind (run row17503Orientation.signs 2 0x817387a1) = box17503_0_gram130_run0 :=
  box17503_0_gram130_run0_eq

def box17503_0_gram130 : Tree 11 := .close 2 0x817387a1
private theorem box17503_0_gram130_checked : box17503_0_gram130.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram129_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram130_run (by decide +kernel)

private def box17503_0_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram129_right.bind (run row17503Orientation.signs 8 0x976292a172a1978121a0a980a280a0879276a285728597a487a175a174a182a17481a25151a870a887a35183a381a0818031))).map Grid.toRows)
private def box17503_0_gram131_run0 : Option (Grid 11) := box17503_0_gram131_run0Rows.map Grid.ofRows
private theorem box17503_0_gram131_run0_eq : (box17503_0_gram129_right.bind (run row17503Orientation.signs 8 0x976292a172a1978121a0a980a280a0879276a285728597a487a175a174a182a17481a25151a870a887a35183a381a0818031)) = box17503_0_gram131_run0 := by decide +kernel

private def box17503_0_gram131_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram131_run0.bind (run row17503Orientation.signs 8 0x976292a172a1978121a0a980a280a0879276a285728597a487a175a174a182a17481))).map Grid.toRows)
private def box17503_0_gram131_run8 : Option (Grid 11) := box17503_0_gram131_run8Rows.map Grid.ofRows
private theorem box17503_0_gram131_run8_eq : (box17503_0_gram131_run0.bind (run row17503Orientation.signs 8 0x976292a172a1978121a0a980a280a0879276a285728597a487a175a174a182a17481)) = box17503_0_gram131_run8 := by decide +kernel

private def box17503_0_gram131_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram131_run8.bind (run row17503Orientation.signs 8 0x976292a172a1978121a0a980a280a0879276))).map Grid.toRows)
private def box17503_0_gram131_run16 : Option (Grid 11) := box17503_0_gram131_run16Rows.map Grid.ofRows
private theorem box17503_0_gram131_run16_eq : (box17503_0_gram131_run8.bind (run row17503Orientation.signs 8 0x976292a172a1978121a0a980a280a0879276)) = box17503_0_gram131_run16 := by decide +kernel

private def box17503_0_gram131_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram131_run16.bind (run row17503Orientation.signs 1 0x9762))).map Grid.toRows)
private def box17503_0_gram131_run24 : Option (Grid 11) := box17503_0_gram131_run24Rows.map Grid.ofRows
private theorem box17503_0_gram131_run24_eq : (box17503_0_gram131_run16.bind (run row17503Orientation.signs 1 0x9762)) = box17503_0_gram131_run24 := by decide +kernel

private theorem box17503_0_gram131_run : box17503_0_gram129_right.bind (run row17503Orientation.signs 25 0x976292a172a1978121a0a980a280a0879276a285728597a487a175a174a182a17481a25151a870a887a35183a381a0818031) = box17503_0_gram131_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x976292a172a1978121a0a980a280a0879276a285728597a487a175a174a182a17481a25151a870a887a35183a381a0818031 box17503_0_gram131_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x976292a172a1978121a0a980a280a0879276a285728597a487a175a174a182a17481 box17503_0_gram131_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x976292a172a1978121a0a980a280a0879276 box17503_0_gram131_run16_eq (box17503_0_gram131_run24_eq)))

def box17503_0_gram131 : Tree 11 := .close 25 0x976292a172a1978121a0a980a280a0879276a285728597a487a175a174a182a17481a25151a870a887a35183a381a0818031
private theorem box17503_0_gram131_checked : box17503_0_gram131.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram129_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram131_run (by decide +kernel)

def box17503_0_gram129 : Tree 11 := .split 6 0xa041408175a853a882a584a1 1 8 (119229662738392) box17503_0_gram130 box17503_0_gram131
private theorem box17503_0_gram129_checked : box17503_0_gram129.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram128_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram129_run box17503_0_gram129_left_eq box17503_0_gram129_right_eq box17503_0_gram130_checked box17503_0_gram131_checked

private def box17503_0_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram128_right.bind (run row17503Orientation.signs 4 0x817387a187a3a381))).map Grid.toRows)
private def box17503_0_gram132_run0 : Option (Grid 11) := box17503_0_gram132_run0Rows.map Grid.ofRows
private theorem box17503_0_gram132_run0_eq : (box17503_0_gram128_right.bind (run row17503Orientation.signs 4 0x817387a187a3a381)) = box17503_0_gram132_run0 := by decide +kernel

private theorem box17503_0_gram132_run : box17503_0_gram128_right.bind (run row17503Orientation.signs 4 0x817387a187a3a381) = box17503_0_gram132_run0 :=
  box17503_0_gram132_run0_eq

def box17503_0_gram132 : Tree 11 := .close 4 0x817387a187a3a381
private theorem box17503_0_gram132_checked : box17503_0_gram132.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram128_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram132_run (by decide +kernel)

def box17503_0_gram128 : Tree 11 := .split 0 0x0 8 10 (-116609310415178) box17503_0_gram129 box17503_0_gram132
private theorem box17503_0_gram128_checked : box17503_0_gram128.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram127_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram128_run box17503_0_gram128_left_eq box17503_0_gram128_right_eq box17503_0_gram129_checked box17503_0_gram132_checked

private theorem box17503_0_gram133_run : box17503_0_gram127_right.bind (run row17503Orientation.signs 0 0x0) = box17503_0_gram127_right :=
  run_from_zero row17503Orientation.signs 0 box17503_0_gram127_right

private def box17503_0_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram127_right 0 0 8 10 (-116609310415178) false).map Grid.toRows)
private def box17503_0_gram133_left : Option (Grid 11) := box17503_0_gram133_leftRows.map Grid.ofRows
private theorem box17503_0_gram133_left_eq : splitChild? row17503Orientation.signs box17503_0_gram127_right 0 0 8 10 (-116609310415178) false = box17503_0_gram133_left := by decide +kernel

private def box17503_0_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram127_right 0 0 8 10 (-116609310415178) true).map Grid.toRows)
private def box17503_0_gram133_right : Option (Grid 11) := box17503_0_gram133_rightRows.map Grid.ofRows
private theorem box17503_0_gram133_right_eq : splitChild? row17503Orientation.signs box17503_0_gram127_right 0 0 8 10 (-116609310415178) true = box17503_0_gram133_right := by decide +kernel

private def box17503_0_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram133_left.bind (run row17503Orientation.signs 4 0xa041408182a584a1))).map Grid.toRows)
private def box17503_0_gram134_run0 : Option (Grid 11) := box17503_0_gram134_run0Rows.map Grid.ofRows
private theorem box17503_0_gram134_run0_eq : (box17503_0_gram133_left.bind (run row17503Orientation.signs 4 0xa041408182a584a1)) = box17503_0_gram134_run0 := by decide +kernel

private theorem box17503_0_gram134_run : box17503_0_gram133_left.bind (run row17503Orientation.signs 4 0xa041408182a584a1) = box17503_0_gram134_run0 :=
  box17503_0_gram134_run0_eq

private def box17503_0_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram134_run0 0 0 1 8 (119229662738392) false).map Grid.toRows)
private def box17503_0_gram134_left : Option (Grid 11) := box17503_0_gram134_leftRows.map Grid.ofRows
private theorem box17503_0_gram134_left_eq : splitChild? row17503Orientation.signs box17503_0_gram134_run0 0 0 1 8 (119229662738392) false = box17503_0_gram134_left := by decide +kernel

private def box17503_0_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram134_run0 0 0 1 8 (119229662738392) true).map Grid.toRows)
private def box17503_0_gram134_right : Option (Grid 11) := box17503_0_gram134_rightRows.map Grid.ofRows
private theorem box17503_0_gram134_right_eq : splitChild? row17503Orientation.signs box17503_0_gram134_run0 0 0 1 8 (119229662738392) true = box17503_0_gram134_right := by decide +kernel

private def box17503_0_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram134_left.bind (run row17503Orientation.signs 8 0x9076908460736072976292a19781a281728140818271a2519041703184a0a9802180215050a85187a08791847183708387a1408184a075a887a3518384a1a381a08187318031))).map Grid.toRows)
private def box17503_0_gram135_run0 : Option (Grid 11) := box17503_0_gram135_run0Rows.map Grid.ofRows
private theorem box17503_0_gram135_run0_eq : (box17503_0_gram134_left.bind (run row17503Orientation.signs 8 0x9076908460736072976292a19781a281728140818271a2519041703184a0a9802180215050a85187a08791847183708387a1408184a075a887a3518384a1a381a08187318031)) = box17503_0_gram135_run0 := by decide +kernel

private def box17503_0_gram135_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram135_run0.bind (run row17503Orientation.signs 8 0x9076908460736072976292a19781a281728140818271a2519041703184a0a9802180215050a85187a08791847183708387a1408184a0))).map Grid.toRows)
private def box17503_0_gram135_run8 : Option (Grid 11) := box17503_0_gram135_run8Rows.map Grid.ofRows
private theorem box17503_0_gram135_run8_eq : (box17503_0_gram135_run0.bind (run row17503Orientation.signs 8 0x9076908460736072976292a19781a281728140818271a2519041703184a0a9802180215050a85187a08791847183708387a1408184a0)) = box17503_0_gram135_run8 := by decide +kernel

private def box17503_0_gram135_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram135_run8.bind (run row17503Orientation.signs 8 0x9076908460736072976292a19781a281728140818271a2519041703184a0a9802180215050a8))).map Grid.toRows)
private def box17503_0_gram135_run16 : Option (Grid 11) := box17503_0_gram135_run16Rows.map Grid.ofRows
private theorem box17503_0_gram135_run16_eq : (box17503_0_gram135_run8.bind (run row17503Orientation.signs 8 0x9076908460736072976292a19781a281728140818271a2519041703184a0a9802180215050a8)) = box17503_0_gram135_run16 := by decide +kernel

private def box17503_0_gram135_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram135_run16.bind (run row17503Orientation.signs 8 0x9076908460736072976292a19781a281728140818271))).map Grid.toRows)
private def box17503_0_gram135_run24 : Option (Grid 11) := box17503_0_gram135_run24Rows.map Grid.ofRows
private theorem box17503_0_gram135_run24_eq : (box17503_0_gram135_run16.bind (run row17503Orientation.signs 8 0x9076908460736072976292a19781a281728140818271)) = box17503_0_gram135_run24 := by decide +kernel

private def box17503_0_gram135_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram135_run24.bind (run row17503Orientation.signs 3 0x907690846073))).map Grid.toRows)
private def box17503_0_gram135_run32 : Option (Grid 11) := box17503_0_gram135_run32Rows.map Grid.ofRows
private theorem box17503_0_gram135_run32_eq : (box17503_0_gram135_run24.bind (run row17503Orientation.signs 3 0x907690846073)) = box17503_0_gram135_run32 := by decide +kernel

private theorem box17503_0_gram135_run : box17503_0_gram134_left.bind (run row17503Orientation.signs 35 0x9076908460736072976292a19781a281728140818271a2519041703184a0a9802180215050a85187a08791847183708387a1408184a075a887a3518384a1a381a08187318031) = box17503_0_gram135_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x9076908460736072976292a19781a281728140818271a2519041703184a0a9802180215050a85187a08791847183708387a1408184a075a887a3518384a1a381a08187318031 box17503_0_gram135_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x9076908460736072976292a19781a281728140818271a2519041703184a0a9802180215050a85187a08791847183708387a1408184a0 box17503_0_gram135_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x9076908460736072976292a19781a281728140818271a2519041703184a0a9802180215050a8 box17503_0_gram135_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x9076908460736072976292a19781a281728140818271 box17503_0_gram135_run24_eq (box17503_0_gram135_run32_eq))))

def box17503_0_gram135 : Tree 11 := .close 35 0x9076908460736072976292a19781a281728140818271a2519041703184a0a9802180215050a85187a08791847183708387a1408184a075a887a3518384a1a381a08187318031
private theorem box17503_0_gram135_checked : box17503_0_gram135.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram134_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram135_run (by decide +kernel)

private def box17503_0_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram134_right.bind (run row17503Orientation.signs 4 0x518375a853a88031))).map Grid.toRows)
private def box17503_0_gram136_run0 : Option (Grid 11) := box17503_0_gram136_run0Rows.map Grid.ofRows
private theorem box17503_0_gram136_run0_eq : (box17503_0_gram134_right.bind (run row17503Orientation.signs 4 0x518375a853a88031)) = box17503_0_gram136_run0 := by decide +kernel

private theorem box17503_0_gram136_run : box17503_0_gram134_right.bind (run row17503Orientation.signs 4 0x518375a853a88031) = box17503_0_gram136_run0 :=
  box17503_0_gram136_run0_eq

private def box17503_0_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram136_run0 0 0 1 10 (77590166124592) false).map Grid.toRows)
private def box17503_0_gram136_left : Option (Grid 11) := box17503_0_gram136_leftRows.map Grid.ofRows
private theorem box17503_0_gram136_left_eq : splitChild? row17503Orientation.signs box17503_0_gram136_run0 0 0 1 10 (77590166124592) false = box17503_0_gram136_left := by decide +kernel

private def box17503_0_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram136_run0 0 0 1 10 (77590166124592) true).map Grid.toRows)
private def box17503_0_gram136_right : Option (Grid 11) := box17503_0_gram136_rightRows.map Grid.ofRows
private theorem box17503_0_gram136_right_eq : splitChild? row17503Orientation.signs box17503_0_gram136_run0 0 0 1 10 (77590166124592) true = box17503_0_gram136_right := by decide +kernel

private def box17503_0_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram136_left.bind (run row17503Orientation.signs 8 0x7296728575a192a1a9819781a251873182a08270215050a85187a08771a49184708387a175a172a17481a25184a051a8518787a375a184a140a1a381a081))).map Grid.toRows)
private def box17503_0_gram137_run0 : Option (Grid 11) := box17503_0_gram137_run0Rows.map Grid.ofRows
private theorem box17503_0_gram137_run0_eq : (box17503_0_gram136_left.bind (run row17503Orientation.signs 8 0x7296728575a192a1a9819781a251873182a08270215050a85187a08771a49184708387a175a172a17481a25184a051a8518787a375a184a140a1a381a081)) = box17503_0_gram137_run0 := by decide +kernel

private def box17503_0_gram137_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram137_run0.bind (run row17503Orientation.signs 8 0x7296728575a192a1a9819781a251873182a08270215050a85187a08771a49184708387a175a172a17481a25184a0))).map Grid.toRows)
private def box17503_0_gram137_run8 : Option (Grid 11) := box17503_0_gram137_run8Rows.map Grid.ofRows
private theorem box17503_0_gram137_run8_eq : (box17503_0_gram137_run0.bind (run row17503Orientation.signs 8 0x7296728575a192a1a9819781a251873182a08270215050a85187a08771a49184708387a175a172a17481a25184a0)) = box17503_0_gram137_run8 := by decide +kernel

private def box17503_0_gram137_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram137_run8.bind (run row17503Orientation.signs 8 0x7296728575a192a1a9819781a251873182a08270215050a85187a08771a4))).map Grid.toRows)
private def box17503_0_gram137_run16 : Option (Grid 11) := box17503_0_gram137_run16Rows.map Grid.ofRows
private theorem box17503_0_gram137_run16_eq : (box17503_0_gram137_run8.bind (run row17503Orientation.signs 8 0x7296728575a192a1a9819781a251873182a08270215050a85187a08771a4)) = box17503_0_gram137_run16 := by decide +kernel

private def box17503_0_gram137_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram137_run16.bind (run row17503Orientation.signs 7 0x7296728575a192a1a9819781a251))).map Grid.toRows)
private def box17503_0_gram137_run24 : Option (Grid 11) := box17503_0_gram137_run24Rows.map Grid.ofRows
private theorem box17503_0_gram137_run24_eq : (box17503_0_gram137_run16.bind (run row17503Orientation.signs 7 0x7296728575a192a1a9819781a251)) = box17503_0_gram137_run24 := by decide +kernel

private theorem box17503_0_gram137_run : box17503_0_gram136_left.bind (run row17503Orientation.signs 31 0x7296728575a192a1a9819781a251873182a08270215050a85187a08771a49184708387a175a172a17481a25184a051a8518787a375a184a140a1a381a081) = box17503_0_gram137_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x7296728575a192a1a9819781a251873182a08270215050a85187a08771a49184708387a175a172a17481a25184a051a8518787a375a184a140a1a381a081 box17503_0_gram137_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x7296728575a192a1a9819781a251873182a08270215050a85187a08771a49184708387a175a172a17481a25184a0 box17503_0_gram137_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x7296728575a192a1a9819781a251873182a08270215050a85187a08771a4 box17503_0_gram137_run16_eq (box17503_0_gram137_run24_eq)))

def box17503_0_gram137 : Tree 11 := .close 31 0x7296728575a192a1a9819781a251873182a08270215050a85187a08771a49184708387a175a172a17481a25184a051a8518787a375a184a140a1a381a081
private theorem box17503_0_gram137_checked : box17503_0_gram137.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram136_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram137_run (by decide +kernel)

private def box17503_0_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram136_right.bind (run row17503Orientation.signs 8 0xa152a291218082702130321021a95187927691a4a97475a174a19781a2517251703175a851a8518771a49184708387a175a174a1748184a0512050a887a384a140a1a381a081a371))).map Grid.toRows)
private def box17503_0_gram138_run0 : Option (Grid 11) := box17503_0_gram138_run0Rows.map Grid.ofRows
private theorem box17503_0_gram138_run0_eq : (box17503_0_gram136_right.bind (run row17503Orientation.signs 8 0xa152a291218082702130321021a95187927691a4a97475a174a19781a2517251703175a851a8518771a49184708387a175a174a1748184a0512050a887a384a140a1a381a081a371)) = box17503_0_gram138_run0 := by decide +kernel

private def box17503_0_gram138_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram138_run0.bind (run row17503Orientation.signs 8 0xa152a291218082702130321021a95187927691a4a97475a174a19781a2517251703175a851a8518771a49184708387a175a174a1748184a0))).map Grid.toRows)
private def box17503_0_gram138_run8 : Option (Grid 11) := box17503_0_gram138_run8Rows.map Grid.ofRows
private theorem box17503_0_gram138_run8_eq : (box17503_0_gram138_run0.bind (run row17503Orientation.signs 8 0xa152a291218082702130321021a95187927691a4a97475a174a19781a2517251703175a851a8518771a49184708387a175a174a1748184a0)) = box17503_0_gram138_run8 := by decide +kernel

private def box17503_0_gram138_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram138_run8.bind (run row17503Orientation.signs 8 0xa152a291218082702130321021a95187927691a4a97475a174a19781a2517251703175a851a85187))).map Grid.toRows)
private def box17503_0_gram138_run16 : Option (Grid 11) := box17503_0_gram138_run16Rows.map Grid.ofRows
private theorem box17503_0_gram138_run16_eq : (box17503_0_gram138_run8.bind (run row17503Orientation.signs 8 0xa152a291218082702130321021a95187927691a4a97475a174a19781a2517251703175a851a85187)) = box17503_0_gram138_run16 := by decide +kernel

private def box17503_0_gram138_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram138_run16.bind (run row17503Orientation.signs 8 0xa152a291218082702130321021a95187927691a4a97475a1))).map Grid.toRows)
private def box17503_0_gram138_run24 : Option (Grid 11) := box17503_0_gram138_run24Rows.map Grid.ofRows
private theorem box17503_0_gram138_run24_eq : (box17503_0_gram138_run16.bind (run row17503Orientation.signs 8 0xa152a291218082702130321021a95187927691a4a97475a1)) = box17503_0_gram138_run24 := by decide +kernel

private def box17503_0_gram138_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram138_run24.bind (run row17503Orientation.signs 4 0xa152a29121808270))).map Grid.toRows)
private def box17503_0_gram138_run32 : Option (Grid 11) := box17503_0_gram138_run32Rows.map Grid.ofRows
private theorem box17503_0_gram138_run32_eq : (box17503_0_gram138_run24.bind (run row17503Orientation.signs 4 0xa152a29121808270)) = box17503_0_gram138_run32 := by decide +kernel

private theorem box17503_0_gram138_run : box17503_0_gram136_right.bind (run row17503Orientation.signs 36 0xa152a291218082702130321021a95187927691a4a97475a174a19781a2517251703175a851a8518771a49184708387a175a174a1748184a0512050a887a384a140a1a381a081a371) = box17503_0_gram138_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0xa152a291218082702130321021a95187927691a4a97475a174a19781a2517251703175a851a8518771a49184708387a175a174a1748184a0512050a887a384a140a1a381a081a371 box17503_0_gram138_run0_eq (run_from_eq row17503Orientation.signs 8 20 0xa152a291218082702130321021a95187927691a4a97475a174a19781a2517251703175a851a8518771a49184708387a175a174a1748184a0 box17503_0_gram138_run8_eq (run_from_eq row17503Orientation.signs 8 12 0xa152a291218082702130321021a95187927691a4a97475a174a19781a2517251703175a851a85187 box17503_0_gram138_run16_eq (run_from_eq row17503Orientation.signs 8 4 0xa152a291218082702130321021a95187927691a4a97475a1 box17503_0_gram138_run24_eq (box17503_0_gram138_run32_eq))))

def box17503_0_gram138 : Tree 11 := .close 36 0xa152a291218082702130321021a95187927691a4a97475a174a19781a2517251703175a851a8518771a49184708387a175a174a1748184a0512050a887a384a140a1a381a081a371
private theorem box17503_0_gram138_checked : box17503_0_gram138.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram136_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram138_run (by decide +kernel)

def box17503_0_gram136 : Tree 11 := .split 4 0x518375a853a88031 1 10 (77590166124592) box17503_0_gram137 box17503_0_gram138
private theorem box17503_0_gram136_checked : box17503_0_gram136.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram134_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram136_run box17503_0_gram136_left_eq box17503_0_gram136_right_eq box17503_0_gram137_checked box17503_0_gram138_checked

def box17503_0_gram134 : Tree 11 := .split 4 0xa041408182a584a1 1 8 (119229662738392) box17503_0_gram135 box17503_0_gram136
private theorem box17503_0_gram134_checked : box17503_0_gram134.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram133_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram134_run box17503_0_gram134_left_eq box17503_0_gram134_right_eq box17503_0_gram135_checked box17503_0_gram136_checked

private def box17503_0_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram133_right.bind (run row17503Orientation.signs 5 0xa041408153a884a1a381))).map Grid.toRows)
private def box17503_0_gram139_run0 : Option (Grid 11) := box17503_0_gram139_run0Rows.map Grid.ofRows
private theorem box17503_0_gram139_run0_eq : (box17503_0_gram133_right.bind (run row17503Orientation.signs 5 0xa041408153a884a1a381)) = box17503_0_gram139_run0 := by decide +kernel

private theorem box17503_0_gram139_run : box17503_0_gram133_right.bind (run row17503Orientation.signs 5 0xa041408153a884a1a381) = box17503_0_gram139_run0 :=
  box17503_0_gram139_run0_eq

private def box17503_0_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram139_run0 0 0 1 8 (119229662738392) false).map Grid.toRows)
private def box17503_0_gram139_left : Option (Grid 11) := box17503_0_gram139_leftRows.map Grid.ofRows
private theorem box17503_0_gram139_left_eq : splitChild? row17503Orientation.signs box17503_0_gram139_run0 0 0 1 8 (119229662738392) false = box17503_0_gram139_left := by decide +kernel

private def box17503_0_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram139_run0 0 0 1 8 (119229662738392) true).map Grid.toRows)
private def box17503_0_gram139_right : Option (Grid 11) := box17503_0_gram139_rightRows.map Grid.ofRows
private theorem box17503_0_gram139_right_eq : splitChild? row17503Orientation.signs box17503_0_gram139_run0 0 0 1 8 (119229662738392) true = box17503_0_gram139_right := by decide +kernel

private def box17503_0_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram139_left.bind (run row17503Orientation.signs 6 0x87a1873171a887a3a3818731))).map Grid.toRows)
private def box17503_0_gram140_run0 : Option (Grid 11) := box17503_0_gram140_run0Rows.map Grid.ofRows
private theorem box17503_0_gram140_run0_eq : (box17503_0_gram139_left.bind (run row17503Orientation.signs 6 0x87a1873171a887a3a3818731)) = box17503_0_gram140_run0 := by decide +kernel

private theorem box17503_0_gram140_run : box17503_0_gram139_left.bind (run row17503Orientation.signs 6 0x87a1873171a887a3a3818731) = box17503_0_gram140_run0 :=
  box17503_0_gram140_run0_eq

def box17503_0_gram140 : Tree 11 := .close 6 0x87a1873171a887a3a3818731
private theorem box17503_0_gram140_checked : box17503_0_gram140.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram139_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram140_run (by decide +kernel)

private def box17503_0_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram139_right.bind (run row17503Orientation.signs 8 0x9276976292a172a19781a25121a0a9805187a087a28591847183708387a175a182a1a251904184a075a851a887a3518384a1a381a08140818031))).map Grid.toRows)
private def box17503_0_gram141_run0 : Option (Grid 11) := box17503_0_gram141_run0Rows.map Grid.ofRows
private theorem box17503_0_gram141_run0_eq : (box17503_0_gram139_right.bind (run row17503Orientation.signs 8 0x9276976292a172a19781a25121a0a9805187a087a28591847183708387a175a182a1a251904184a075a851a887a3518384a1a381a08140818031)) = box17503_0_gram141_run0 := by decide +kernel

private def box17503_0_gram141_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram141_run0.bind (run row17503Orientation.signs 8 0x9276976292a172a19781a25121a0a9805187a087a28591847183708387a175a182a1a251904184a075a8))).map Grid.toRows)
private def box17503_0_gram141_run8 : Option (Grid 11) := box17503_0_gram141_run8Rows.map Grid.ofRows
private theorem box17503_0_gram141_run8_eq : (box17503_0_gram141_run0.bind (run row17503Orientation.signs 8 0x9276976292a172a19781a25121a0a9805187a087a28591847183708387a175a182a1a251904184a075a8)) = box17503_0_gram141_run8 := by decide +kernel

private def box17503_0_gram141_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram141_run8.bind (run row17503Orientation.signs 8 0x9276976292a172a19781a25121a0a9805187a087a28591847183))).map Grid.toRows)
private def box17503_0_gram141_run16 : Option (Grid 11) := box17503_0_gram141_run16Rows.map Grid.ofRows
private theorem box17503_0_gram141_run16_eq : (box17503_0_gram141_run8.bind (run row17503Orientation.signs 8 0x9276976292a172a19781a25121a0a9805187a087a28591847183)) = box17503_0_gram141_run16 := by decide +kernel

private def box17503_0_gram141_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram141_run16.bind (run row17503Orientation.signs 5 0x9276976292a172a19781))).map Grid.toRows)
private def box17503_0_gram141_run24 : Option (Grid 11) := box17503_0_gram141_run24Rows.map Grid.ofRows
private theorem box17503_0_gram141_run24_eq : (box17503_0_gram141_run16.bind (run row17503Orientation.signs 5 0x9276976292a172a19781)) = box17503_0_gram141_run24 := by decide +kernel

private theorem box17503_0_gram141_run : box17503_0_gram139_right.bind (run row17503Orientation.signs 29 0x9276976292a172a19781a25121a0a9805187a087a28591847183708387a175a182a1a251904184a075a851a887a3518384a1a381a08140818031) = box17503_0_gram141_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x9276976292a172a19781a25121a0a9805187a087a28591847183708387a175a182a1a251904184a075a851a887a3518384a1a381a08140818031 box17503_0_gram141_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x9276976292a172a19781a25121a0a9805187a087a28591847183708387a175a182a1a251904184a075a8 box17503_0_gram141_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x9276976292a172a19781a25121a0a9805187a087a28591847183 box17503_0_gram141_run16_eq (box17503_0_gram141_run24_eq)))

def box17503_0_gram141 : Tree 11 := .close 29 0x9276976292a172a19781a25121a0a9805187a087a28591847183708387a175a182a1a251904184a075a851a887a3518384a1a381a08140818031
private theorem box17503_0_gram141_checked : box17503_0_gram141.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram139_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram141_run (by decide +kernel)

def box17503_0_gram139 : Tree 11 := .split 5 0xa041408153a884a1a381 1 8 (119229662738392) box17503_0_gram140 box17503_0_gram141
private theorem box17503_0_gram139_checked : box17503_0_gram139.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram133_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram139_run box17503_0_gram139_left_eq box17503_0_gram139_right_eq box17503_0_gram140_checked box17503_0_gram141_checked

def box17503_0_gram133 : Tree 11 := .split 0 0x0 8 10 (-116609310415178) box17503_0_gram134 box17503_0_gram139
private theorem box17503_0_gram133_checked : box17503_0_gram133.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram127_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram133_run box17503_0_gram133_left_eq box17503_0_gram133_right_eq box17503_0_gram134_checked box17503_0_gram139_checked

def box17503_0_gram127 : Tree 11 := .split 2 0x40314381 1 10 (64583784694397) box17503_0_gram128 box17503_0_gram133
theorem box17503_0_gram127_checked : box17503_0_gram127.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram126_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram127_run box17503_0_gram127_left_eq box17503_0_gram127_right_eq box17503_0_gram128_checked box17503_0_gram133_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
