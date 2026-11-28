module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box04.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box04.Bounds

/-! # Gram checks for row 36647 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_4_gram416_run : box36647_4_gram392_right.bind (run row36647Orientation.signs 0 0x0) = box36647_4_gram392_right :=
  run_from_zero row36647Orientation.signs 0 box36647_4_gram392_right

private def box36647_4_gram416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram392_right 0 0 5 6 (145103347932143) false).map Grid.toRows)
private def box36647_4_gram416_left : Option (Grid 11) := box36647_4_gram416_leftRows.map Grid.ofRows
private theorem box36647_4_gram416_left_eq : splitChild? row36647Orientation.signs box36647_4_gram392_right 0 0 5 6 (145103347932143) false = box36647_4_gram416_left := by decide +kernel

private def box36647_4_gram416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram392_right 0 0 5 6 (145103347932143) true).map Grid.toRows)
private def box36647_4_gram416_right : Option (Grid 11) := box36647_4_gram416_rightRows.map Grid.ofRows
private theorem box36647_4_gram416_right_eq : splitChild? row36647Orientation.signs box36647_4_gram392_right 0 0 5 6 (145103347932143) true = box36647_4_gram416_right := by decide +kernel

private def box36647_4_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram416_left.bind (run row36647Orientation.signs 3 0x615221a5a265))).map Grid.toRows)
private def box36647_4_gram417_run0 : Option (Grid 11) := box36647_4_gram417_run0Rows.map Grid.ofRows
private theorem box36647_4_gram417_run0_eq : (box36647_4_gram416_left.bind (run row36647Orientation.signs 3 0x615221a5a265)) = box36647_4_gram417_run0 := by decide +kernel

private theorem box36647_4_gram417_run : box36647_4_gram416_left.bind (run row36647Orientation.signs 3 0x615221a5a265) = box36647_4_gram417_run0 :=
  box36647_4_gram417_run0_eq

private def box36647_4_gram417_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram417_run0 0 0 4 6 (-119471492268052) false).map Grid.toRows)
private def box36647_4_gram417_left : Option (Grid 11) := box36647_4_gram417_leftRows.map Grid.ofRows
private theorem box36647_4_gram417_left_eq : splitChild? row36647Orientation.signs box36647_4_gram417_run0 0 0 4 6 (-119471492268052) false = box36647_4_gram417_left := by decide +kernel

private def box36647_4_gram417_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram417_run0 0 0 4 6 (-119471492268052) true).map Grid.toRows)
private def box36647_4_gram417_right : Option (Grid 11) := box36647_4_gram417_rightRows.map Grid.ofRows
private theorem box36647_4_gram417_right_eq : splitChild? row36647Orientation.signs box36647_4_gram417_run0 0 0 4 6 (-119471492268052) true = box36647_4_gram417_right := by decide +kernel

private theorem box36647_4_gram418_run : box36647_4_gram417_left.bind (run row36647Orientation.signs 0 0x0) = box36647_4_gram417_left :=
  run_from_zero row36647Orientation.signs 0 box36647_4_gram417_left

private def box36647_4_gram418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram417_left 0 0 4 5 (119471492268051) false).map Grid.toRows)
private def box36647_4_gram418_left : Option (Grid 11) := box36647_4_gram418_leftRows.map Grid.ofRows
private theorem box36647_4_gram418_left_eq : splitChild? row36647Orientation.signs box36647_4_gram417_left 0 0 4 5 (119471492268051) false = box36647_4_gram418_left := by decide +kernel

private def box36647_4_gram418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram417_left 0 0 4 5 (119471492268051) true).map Grid.toRows)
private def box36647_4_gram418_right : Option (Grid 11) := box36647_4_gram418_rightRows.map Grid.ofRows
private theorem box36647_4_gram418_right_eq : splitChild? row36647Orientation.signs box36647_4_gram417_left 0 0 4 5 (119471492268051) true = box36647_4_gram418_right := by decide +kernel

private theorem box36647_4_gram419_run : box36647_4_gram418_left.bind (run row36647Orientation.signs 0 0x0) = box36647_4_gram418_left :=
  run_from_zero row36647Orientation.signs 0 box36647_4_gram418_left

private def box36647_4_gram419_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram418_left 0 0 5 6 (119471492268051) false).map Grid.toRows)
private def box36647_4_gram419_left : Option (Grid 11) := box36647_4_gram419_leftRows.map Grid.ofRows
private theorem box36647_4_gram419_left_eq : splitChild? row36647Orientation.signs box36647_4_gram418_left 0 0 5 6 (119471492268051) false = box36647_4_gram419_left := by decide +kernel

private def box36647_4_gram419_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram418_left 0 0 5 6 (119471492268051) true).map Grid.toRows)
private def box36647_4_gram419_right : Option (Grid 11) := box36647_4_gram419_rightRows.map Grid.ofRows
private theorem box36647_4_gram419_right_eq : splitChild? row36647Orientation.signs box36647_4_gram418_left 0 0 5 6 (119471492268051) true = box36647_4_gram419_right := by decide +kernel

private def box36647_4_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram419_left.bind (run row36647Orientation.signs 6 0x6542425142a621a5a465a265))).map Grid.toRows)
private def box36647_4_gram420_run0 : Option (Grid 11) := box36647_4_gram420_run0Rows.map Grid.ofRows
private theorem box36647_4_gram420_run0_eq : (box36647_4_gram419_left.bind (run row36647Orientation.signs 6 0x6542425142a621a5a465a265)) = box36647_4_gram420_run0 := by decide +kernel

private theorem box36647_4_gram420_run : box36647_4_gram419_left.bind (run row36647Orientation.signs 6 0x6542425142a621a5a465a265) = box36647_4_gram420_run0 :=
  box36647_4_gram420_run0_eq

def box36647_4_gram420 : Tree 11 := .close 6 0x6542425142a621a5a465a265
private theorem box36647_4_gram420_checked : box36647_4_gram420.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram419_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram420_run (by decide +kernel)

private def box36647_4_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram419_right.bind (run row36647Orientation.signs 8 0x4251429692a421a4a964a462a452425142a621a5a265))).map Grid.toRows)
private def box36647_4_gram421_run0 : Option (Grid 11) := box36647_4_gram421_run0Rows.map Grid.ofRows
private theorem box36647_4_gram421_run0_eq : (box36647_4_gram419_right.bind (run row36647Orientation.signs 8 0x4251429692a421a4a964a462a452425142a621a5a265)) = box36647_4_gram421_run0 := by decide +kernel

private def box36647_4_gram421_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram421_run0.bind (run row36647Orientation.signs 3 0x4251429692a4))).map Grid.toRows)
private def box36647_4_gram421_run8 : Option (Grid 11) := box36647_4_gram421_run8Rows.map Grid.ofRows
private theorem box36647_4_gram421_run8_eq : (box36647_4_gram421_run0.bind (run row36647Orientation.signs 3 0x4251429692a4)) = box36647_4_gram421_run8 := by decide +kernel

private theorem box36647_4_gram421_run : box36647_4_gram419_right.bind (run row36647Orientation.signs 11 0x4251429692a421a4a964a462a452425142a621a5a265) = box36647_4_gram421_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x4251429692a421a4a964a462a452425142a621a5a265 box36647_4_gram421_run0_eq (box36647_4_gram421_run8_eq)

def box36647_4_gram421 : Tree 11 := .close 11 0x4251429692a421a4a964a462a452425142a621a5a265
private theorem box36647_4_gram421_checked : box36647_4_gram421.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram419_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram421_run (by decide +kernel)

def box36647_4_gram419 : Tree 11 := .split 0 0x0 5 6 (119471492268051) box36647_4_gram420 box36647_4_gram421
private theorem box36647_4_gram419_checked : box36647_4_gram419.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram418_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram419_run box36647_4_gram419_left_eq box36647_4_gram419_right_eq box36647_4_gram420_checked box36647_4_gram421_checked

private def box36647_4_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram418_right.bind (run row36647Orientation.signs 8 0x429692a4a264a462a961425121a942969164615292a1a96121a961949154615221a992767694a96495649154a4517451))).map Grid.toRows)
private def box36647_4_gram422_run0 : Option (Grid 11) := box36647_4_gram422_run0Rows.map Grid.ofRows
private theorem box36647_4_gram422_run0_eq : (box36647_4_gram418_right.bind (run row36647Orientation.signs 8 0x429692a4a264a462a961425121a942969164615292a1a96121a961949154615221a992767694a96495649154a4517451)) = box36647_4_gram422_run0 := by decide +kernel

private def box36647_4_gram422_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram422_run0.bind (run row36647Orientation.signs 8 0x429692a4a264a462a961425121a942969164615292a1a96121a9619491546152))).map Grid.toRows)
private def box36647_4_gram422_run8 : Option (Grid 11) := box36647_4_gram422_run8Rows.map Grid.ofRows
private theorem box36647_4_gram422_run8_eq : (box36647_4_gram422_run0.bind (run row36647Orientation.signs 8 0x429692a4a264a462a961425121a942969164615292a1a96121a9619491546152)) = box36647_4_gram422_run8 := by decide +kernel

private def box36647_4_gram422_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram422_run8.bind (run row36647Orientation.signs 8 0x429692a4a264a462a961425121a94296))).map Grid.toRows)
private def box36647_4_gram422_run16 : Option (Grid 11) := box36647_4_gram422_run16Rows.map Grid.ofRows
private theorem box36647_4_gram422_run16_eq : (box36647_4_gram422_run8.bind (run row36647Orientation.signs 8 0x429692a4a264a462a961425121a94296)) = box36647_4_gram422_run16 := by decide +kernel

private theorem box36647_4_gram422_run : box36647_4_gram418_right.bind (run row36647Orientation.signs 24 0x429692a4a264a462a961425121a942969164615292a1a96121a961949154615221a992767694a96495649154a4517451) = box36647_4_gram422_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x429692a4a264a462a961425121a942969164615292a1a96121a961949154615221a992767694a96495649154a4517451 box36647_4_gram422_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x429692a4a264a462a961425121a942969164615292a1a96121a9619491546152 box36647_4_gram422_run8_eq (box36647_4_gram422_run16_eq))

def box36647_4_gram422 : Tree 11 := .close 24 0x429692a4a264a462a961425121a942969164615292a1a96121a961949154615221a992767694a96495649154a4517451
private theorem box36647_4_gram422_checked : box36647_4_gram422.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram418_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram422_run (by decide +kernel)

def box36647_4_gram418 : Tree 11 := .split 0 0x0 4 5 (119471492268051) box36647_4_gram419 box36647_4_gram422
private theorem box36647_4_gram418_checked : box36647_4_gram418.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram417_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram418_run box36647_4_gram418_left_eq box36647_4_gram418_right_eq box36647_4_gram419_checked box36647_4_gram422_checked

private def box36647_4_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram417_right.bind (run row36647Orientation.signs 1 0x9564))).map Grid.toRows)
private def box36647_4_gram423_run0 : Option (Grid 11) := box36647_4_gram423_run0Rows.map Grid.ofRows
private theorem box36647_4_gram423_run0_eq : (box36647_4_gram417_right.bind (run row36647Orientation.signs 1 0x9564)) = box36647_4_gram423_run0 := by decide +kernel

private theorem box36647_4_gram423_run : box36647_4_gram417_right.bind (run row36647Orientation.signs 1 0x9564) = box36647_4_gram423_run0 :=
  box36647_4_gram423_run0_eq

private def box36647_4_gram423_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram423_run0 0 0 4 5 (119471492268051) false).map Grid.toRows)
private def box36647_4_gram423_left : Option (Grid 11) := box36647_4_gram423_leftRows.map Grid.ofRows
private theorem box36647_4_gram423_left_eq : splitChild? row36647Orientation.signs box36647_4_gram423_run0 0 0 4 5 (119471492268051) false = box36647_4_gram423_left := by decide +kernel

private def box36647_4_gram423_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram423_run0 0 0 4 5 (119471492268051) true).map Grid.toRows)
private def box36647_4_gram423_right : Option (Grid 11) := box36647_4_gram423_rightRows.map Grid.ofRows
private theorem box36647_4_gram423_right_eq : splitChild? row36647Orientation.signs box36647_4_gram423_run0 0 0 4 5 (119471492268051) true = box36647_4_gram423_right := by decide +kernel

private def box36647_4_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram423_left.bind (run row36647Orientation.signs 8 0x526464526542425142a621a6a46561949154))).map Grid.toRows)
private def box36647_4_gram424_run0 : Option (Grid 11) := box36647_4_gram424_run0Rows.map Grid.ofRows
private theorem box36647_4_gram424_run0_eq : (box36647_4_gram423_left.bind (run row36647Orientation.signs 8 0x526464526542425142a621a6a46561949154)) = box36647_4_gram424_run0 := by decide +kernel

private def box36647_4_gram424_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram424_run0.bind (run row36647Orientation.signs 1 0x5264))).map Grid.toRows)
private def box36647_4_gram424_run8 : Option (Grid 11) := box36647_4_gram424_run8Rows.map Grid.ofRows
private theorem box36647_4_gram424_run8_eq : (box36647_4_gram424_run0.bind (run row36647Orientation.signs 1 0x5264)) = box36647_4_gram424_run8 := by decide +kernel

private theorem box36647_4_gram424_run : box36647_4_gram423_left.bind (run row36647Orientation.signs 9 0x526464526542425142a621a6a46561949154) = box36647_4_gram424_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x526464526542425142a621a6a46561949154 box36647_4_gram424_run0_eq (box36647_4_gram424_run8_eq)

def box36647_4_gram424 : Tree 11 := .close 9 0x526464526542425142a621a6a46561949154
private theorem box36647_4_gram424_checked : box36647_4_gram424.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram423_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram424_run (by decide +kernel)

private def box36647_4_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram423_right.bind (run row36647Orientation.signs 8 0x964292a1a961425142a621a69276a2656194a2649164765261526542425142a621a661949154a451))).map Grid.toRows)
private def box36647_4_gram425_run0 : Option (Grid 11) := box36647_4_gram425_run0Rows.map Grid.ofRows
private theorem box36647_4_gram425_run0_eq : (box36647_4_gram423_right.bind (run row36647Orientation.signs 8 0x964292a1a961425142a621a69276a2656194a2649164765261526542425142a621a661949154a451)) = box36647_4_gram425_run0 := by decide +kernel

private def box36647_4_gram425_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram425_run0.bind (run row36647Orientation.signs 8 0x964292a1a961425142a621a69276a2656194a26491647652))).map Grid.toRows)
private def box36647_4_gram425_run8 : Option (Grid 11) := box36647_4_gram425_run8Rows.map Grid.ofRows
private theorem box36647_4_gram425_run8_eq : (box36647_4_gram425_run0.bind (run row36647Orientation.signs 8 0x964292a1a961425142a621a69276a2656194a26491647652)) = box36647_4_gram425_run8 := by decide +kernel

private def box36647_4_gram425_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram425_run8.bind (run row36647Orientation.signs 4 0x964292a1a9614251))).map Grid.toRows)
private def box36647_4_gram425_run16 : Option (Grid 11) := box36647_4_gram425_run16Rows.map Grid.ofRows
private theorem box36647_4_gram425_run16_eq : (box36647_4_gram425_run8.bind (run row36647Orientation.signs 4 0x964292a1a9614251)) = box36647_4_gram425_run16 := by decide +kernel

private theorem box36647_4_gram425_run : box36647_4_gram423_right.bind (run row36647Orientation.signs 20 0x964292a1a961425142a621a69276a2656194a2649164765261526542425142a621a661949154a451) = box36647_4_gram425_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x964292a1a961425142a621a69276a2656194a2649164765261526542425142a621a661949154a451 box36647_4_gram425_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x964292a1a961425142a621a69276a2656194a26491647652 box36647_4_gram425_run8_eq (box36647_4_gram425_run16_eq))

def box36647_4_gram425 : Tree 11 := .close 20 0x964292a1a961425142a621a69276a2656194a2649164765261526542425142a621a661949154a451
private theorem box36647_4_gram425_checked : box36647_4_gram425.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram423_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram425_run (by decide +kernel)

def box36647_4_gram423 : Tree 11 := .split 1 0x9564 4 5 (119471492268051) box36647_4_gram424 box36647_4_gram425
private theorem box36647_4_gram423_checked : box36647_4_gram423.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram417_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram423_run box36647_4_gram423_left_eq box36647_4_gram423_right_eq box36647_4_gram424_checked box36647_4_gram425_checked

def box36647_4_gram417 : Tree 11 := .split 3 0x615221a5a265 4 6 (-119471492268052) box36647_4_gram418 box36647_4_gram423
private theorem box36647_4_gram417_checked : box36647_4_gram417.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram416_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram417_run box36647_4_gram417_left_eq box36647_4_gram417_right_eq box36647_4_gram418_checked box36647_4_gram423_checked

private def box36647_4_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram416_right.bind (run row36647Orientation.signs 8 0x4251215050626052745171a2506260529276a265506276526052))).map Grid.toRows)
private def box36647_4_gram426_run0 : Option (Grid 11) := box36647_4_gram426_run0Rows.map Grid.ofRows
private theorem box36647_4_gram426_run0_eq : (box36647_4_gram416_right.bind (run row36647Orientation.signs 8 0x4251215050626052745171a2506260529276a265506276526052)) = box36647_4_gram426_run0 := by decide +kernel

private def box36647_4_gram426_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram426_run0.bind (run row36647Orientation.signs 5 0x42512150506260527451))).map Grid.toRows)
private def box36647_4_gram426_run8 : Option (Grid 11) := box36647_4_gram426_run8Rows.map Grid.ofRows
private theorem box36647_4_gram426_run8_eq : (box36647_4_gram426_run0.bind (run row36647Orientation.signs 5 0x42512150506260527451)) = box36647_4_gram426_run8 := by decide +kernel

private theorem box36647_4_gram426_run : box36647_4_gram416_right.bind (run row36647Orientation.signs 13 0x4251215050626052745171a2506260529276a265506276526052) = box36647_4_gram426_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x4251215050626052745171a2506260529276a265506276526052 box36647_4_gram426_run0_eq (box36647_4_gram426_run8_eq)

private def box36647_4_gram426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram426_run8 0 0 4 6 (-119471492268052) false).map Grid.toRows)
private def box36647_4_gram426_left : Option (Grid 11) := box36647_4_gram426_leftRows.map Grid.ofRows
private theorem box36647_4_gram426_left_eq : splitChild? row36647Orientation.signs box36647_4_gram426_run8 0 0 4 6 (-119471492268052) false = box36647_4_gram426_left := by decide +kernel

private def box36647_4_gram426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram426_run8 0 0 4 6 (-119471492268052) true).map Grid.toRows)
private def box36647_4_gram426_right : Option (Grid 11) := box36647_4_gram426_rightRows.map Grid.ofRows
private theorem box36647_4_gram426_right_eq : splitChild? row36647Orientation.signs box36647_4_gram426_run8 0 0 4 6 (-119471492268052) true = box36647_4_gram426_right := by decide +kernel

private def box36647_4_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram426_left.bind (run row36647Orientation.signs 8 0x4296a96491549562a45292a14296a96491549562a45292a14296a96491549562a45292a142969154956292a1a96491549562a452429692a1a96491549562a452429692a1a964a452429692a19154a9649564))).map Grid.toRows)
private def box36647_4_gram427_run0 : Option (Grid 11) := box36647_4_gram427_run0Rows.map Grid.ofRows
private theorem box36647_4_gram427_run0_eq : (box36647_4_gram426_left.bind (run row36647Orientation.signs 8 0x4296a96491549562a45292a14296a96491549562a45292a14296a96491549562a45292a142969154956292a1a96491549562a452429692a1a96491549562a452429692a1a964a452429692a19154a9649564)) = box36647_4_gram427_run0 := by decide +kernel

private def box36647_4_gram427_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram427_run0.bind (run row36647Orientation.signs 8 0x4296a96491549562a45292a14296a96491549562a45292a14296a96491549562a45292a142969154956292a1a96491549562a452429692a1a96491549562a4524296))).map Grid.toRows)
private def box36647_4_gram427_run8 : Option (Grid 11) := box36647_4_gram427_run8Rows.map Grid.ofRows
private theorem box36647_4_gram427_run8_eq : (box36647_4_gram427_run0.bind (run row36647Orientation.signs 8 0x4296a96491549562a45292a14296a96491549562a45292a14296a96491549562a45292a142969154956292a1a96491549562a452429692a1a96491549562a4524296)) = box36647_4_gram427_run8 := by decide +kernel

private def box36647_4_gram427_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram427_run8.bind (run row36647Orientation.signs 8 0x4296a96491549562a45292a14296a96491549562a45292a14296a96491549562a45292a142969154956292a1a96491549562))).map Grid.toRows)
private def box36647_4_gram427_run16 : Option (Grid 11) := box36647_4_gram427_run16Rows.map Grid.ofRows
private theorem box36647_4_gram427_run16_eq : (box36647_4_gram427_run8.bind (run row36647Orientation.signs 8 0x4296a96491549562a45292a14296a96491549562a45292a14296a96491549562a45292a142969154956292a1a96491549562)) = box36647_4_gram427_run16 := by decide +kernel

private def box36647_4_gram427_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram427_run16.bind (run row36647Orientation.signs 8 0x4296a96491549562a45292a14296a96491549562a45292a14296a96491549562a452))).map Grid.toRows)
private def box36647_4_gram427_run24 : Option (Grid 11) := box36647_4_gram427_run24Rows.map Grid.ofRows
private theorem box36647_4_gram427_run24_eq : (box36647_4_gram427_run16.bind (run row36647Orientation.signs 8 0x4296a96491549562a45292a14296a96491549562a45292a14296a96491549562a452)) = box36647_4_gram427_run24 := by decide +kernel

private def box36647_4_gram427_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram427_run24.bind (run row36647Orientation.signs 8 0x4296a96491549562a45292a14296a9649154))).map Grid.toRows)
private def box36647_4_gram427_run32 : Option (Grid 11) := box36647_4_gram427_run32Rows.map Grid.ofRows
private theorem box36647_4_gram427_run32_eq : (box36647_4_gram427_run24.bind (run row36647Orientation.signs 8 0x4296a96491549562a45292a14296a9649154)) = box36647_4_gram427_run32 := by decide +kernel

private def box36647_4_gram427_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram427_run32.bind (run row36647Orientation.signs 1 0x4296))).map Grid.toRows)
private def box36647_4_gram427_run40 : Option (Grid 11) := box36647_4_gram427_run40Rows.map Grid.ofRows
private theorem box36647_4_gram427_run40_eq : (box36647_4_gram427_run32.bind (run row36647Orientation.signs 1 0x4296)) = box36647_4_gram427_run40 := by decide +kernel

private theorem box36647_4_gram427_run : box36647_4_gram426_left.bind (run row36647Orientation.signs 41 0x4296a96491549562a45292a14296a96491549562a45292a14296a96491549562a45292a142969154956292a1a96491549562a452429692a1a96491549562a452429692a1a964a452429692a19154a9649564) = box36647_4_gram427_run40 :=
  run_from_eq row36647Orientation.signs 8 33 0x4296a96491549562a45292a14296a96491549562a45292a14296a96491549562a45292a142969154956292a1a96491549562a452429692a1a96491549562a452429692a1a964a452429692a19154a9649564 box36647_4_gram427_run0_eq (run_from_eq row36647Orientation.signs 8 25 0x4296a96491549562a45292a14296a96491549562a45292a14296a96491549562a45292a142969154956292a1a96491549562a452429692a1a96491549562a4524296 box36647_4_gram427_run8_eq (run_from_eq row36647Orientation.signs 8 17 0x4296a96491549562a45292a14296a96491549562a45292a14296a96491549562a45292a142969154956292a1a96491549562 box36647_4_gram427_run16_eq (run_from_eq row36647Orientation.signs 8 9 0x4296a96491549562a45292a14296a96491549562a45292a14296a96491549562a452 box36647_4_gram427_run24_eq (run_from_eq row36647Orientation.signs 8 1 0x4296a96491549562a45292a14296a9649154 box36647_4_gram427_run32_eq (box36647_4_gram427_run40_eq)))))

private def box36647_4_gram427_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram427_run40 0 0 5 6 (170735203596235) false).map Grid.toRows)
private def box36647_4_gram427_left : Option (Grid 11) := box36647_4_gram427_leftRows.map Grid.ofRows
private theorem box36647_4_gram427_left_eq : splitChild? row36647Orientation.signs box36647_4_gram427_run40 0 0 5 6 (170735203596235) false = box36647_4_gram427_left := by decide +kernel

private def box36647_4_gram427_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram427_run40 0 0 5 6 (170735203596235) true).map Grid.toRows)
private def box36647_4_gram427_right : Option (Grid 11) := box36647_4_gram427_rightRows.map Grid.ofRows
private theorem box36647_4_gram427_right_eq : splitChild? row36647Orientation.signs box36647_4_gram427_run40 0 0 5 6 (170735203596235) true = box36647_4_gram427_right := by decide +kernel

private def box36647_4_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram427_left.bind (run row36647Orientation.signs 8 0x62949264425121a94296a964916491549562a462a452615292a1a961425121a94296a2656194a96491549562a452615292a1))).map Grid.toRows)
private def box36647_4_gram428_run0 : Option (Grid 11) := box36647_4_gram428_run0Rows.map Grid.ofRows
private theorem box36647_4_gram428_run0_eq : (box36647_4_gram427_left.bind (run row36647Orientation.signs 8 0x62949264425121a94296a964916491549562a462a452615292a1a961425121a94296a2656194a96491549562a452615292a1)) = box36647_4_gram428_run0 := by decide +kernel

private def box36647_4_gram428_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram428_run0.bind (run row36647Orientation.signs 8 0x62949264425121a94296a964916491549562a462a452615292a1a961425121a94296))).map Grid.toRows)
private def box36647_4_gram428_run8 : Option (Grid 11) := box36647_4_gram428_run8Rows.map Grid.ofRows
private theorem box36647_4_gram428_run8_eq : (box36647_4_gram428_run0.bind (run row36647Orientation.signs 8 0x62949264425121a94296a964916491549562a462a452615292a1a961425121a94296)) = box36647_4_gram428_run8 := by decide +kernel

private def box36647_4_gram428_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram428_run8.bind (run row36647Orientation.signs 8 0x62949264425121a94296a964916491549562))).map Grid.toRows)
private def box36647_4_gram428_run16 : Option (Grid 11) := box36647_4_gram428_run16Rows.map Grid.ofRows
private theorem box36647_4_gram428_run16_eq : (box36647_4_gram428_run8.bind (run row36647Orientation.signs 8 0x62949264425121a94296a964916491549562)) = box36647_4_gram428_run16 := by decide +kernel

private def box36647_4_gram428_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram428_run16.bind (run row36647Orientation.signs 1 0x6294))).map Grid.toRows)
private def box36647_4_gram428_run24 : Option (Grid 11) := box36647_4_gram428_run24Rows.map Grid.ofRows
private theorem box36647_4_gram428_run24_eq : (box36647_4_gram428_run16.bind (run row36647Orientation.signs 1 0x6294)) = box36647_4_gram428_run24 := by decide +kernel

private theorem box36647_4_gram428_run : box36647_4_gram427_left.bind (run row36647Orientation.signs 25 0x62949264425121a94296a964916491549562a462a452615292a1a961425121a94296a2656194a96491549562a452615292a1) = box36647_4_gram428_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0x62949264425121a94296a964916491549562a462a452615292a1a961425121a94296a2656194a96491549562a452615292a1 box36647_4_gram428_run0_eq (run_from_eq row36647Orientation.signs 8 9 0x62949264425121a94296a964916491549562a462a452615292a1a961425121a94296 box36647_4_gram428_run8_eq (run_from_eq row36647Orientation.signs 8 1 0x62949264425121a94296a964916491549562 box36647_4_gram428_run16_eq (box36647_4_gram428_run24_eq)))

def box36647_4_gram428 : Tree 11 := .close 25 0x62949264425121a94296a964916491549562a462a452615292a1a961425121a94296a2656194a96491549562a452615292a1
private theorem box36647_4_gram428_checked : box36647_4_gram428.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram427_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram428_run (by decide +kernel)

private def box36647_4_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram427_right.bind (run row36647Orientation.signs 8 0x425121a94296927692a4a96491549562a452764292a1425121a97465a265915495627652))).map Grid.toRows)
private def box36647_4_gram429_run0 : Option (Grid 11) := box36647_4_gram429_run0Rows.map Grid.ofRows
private theorem box36647_4_gram429_run0_eq : (box36647_4_gram427_right.bind (run row36647Orientation.signs 8 0x425121a94296927692a4a96491549562a452764292a1425121a97465a265915495627652)) = box36647_4_gram429_run0 := by decide +kernel

private def box36647_4_gram429_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram429_run0.bind (run row36647Orientation.signs 8 0x425121a94296927692a4a96491549562a4527642))).map Grid.toRows)
private def box36647_4_gram429_run8 : Option (Grid 11) := box36647_4_gram429_run8Rows.map Grid.ofRows
private theorem box36647_4_gram429_run8_eq : (box36647_4_gram429_run0.bind (run row36647Orientation.signs 8 0x425121a94296927692a4a96491549562a4527642)) = box36647_4_gram429_run8 := by decide +kernel

private def box36647_4_gram429_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram429_run8.bind (run row36647Orientation.signs 2 0x425121a9))).map Grid.toRows)
private def box36647_4_gram429_run16 : Option (Grid 11) := box36647_4_gram429_run16Rows.map Grid.ofRows
private theorem box36647_4_gram429_run16_eq : (box36647_4_gram429_run8.bind (run row36647Orientation.signs 2 0x425121a9)) = box36647_4_gram429_run16 := by decide +kernel

private theorem box36647_4_gram429_run : box36647_4_gram427_right.bind (run row36647Orientation.signs 18 0x425121a94296927692a4a96491549562a452764292a1425121a97465a265915495627652) = box36647_4_gram429_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x425121a94296927692a4a96491549562a452764292a1425121a97465a265915495627652 box36647_4_gram429_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x425121a94296927692a4a96491549562a4527642 box36647_4_gram429_run8_eq (box36647_4_gram429_run16_eq))

def box36647_4_gram429 : Tree 11 := .close 18 0x425121a94296927692a4a96491549562a452764292a1425121a97465a265915495627652
private theorem box36647_4_gram429_checked : box36647_4_gram429.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram427_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram429_run (by decide +kernel)

def box36647_4_gram427 : Tree 11 := .split 41 0x4296a96491549562a45292a14296a96491549562a45292a14296a96491549562a45292a142969154956292a1a96491549562a452429692a1a96491549562a452429692a1a964a452429692a19154a9649564 5 6 (170735203596235) box36647_4_gram428 box36647_4_gram429
private theorem box36647_4_gram427_checked : box36647_4_gram427.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram426_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram427_run box36647_4_gram427_left_eq box36647_4_gram427_right_eq box36647_4_gram428_checked box36647_4_gram429_checked

private def box36647_4_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram426_right.bind (run row36647Orientation.signs 8 0x92646472764292a1425121a9927642767694a964a264915495627462a45292a1425121a9a964a264a4524276429692a19154a9649564))).map Grid.toRows)
private def box36647_4_gram430_run0 : Option (Grid 11) := box36647_4_gram430_run0Rows.map Grid.ofRows
private theorem box36647_4_gram430_run0_eq : (box36647_4_gram426_right.bind (run row36647Orientation.signs 8 0x92646472764292a1425121a9927642767694a964a264915495627462a45292a1425121a9a964a264a4524276429692a19154a9649564)) = box36647_4_gram430_run0 := by decide +kernel

private def box36647_4_gram430_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram430_run0.bind (run row36647Orientation.signs 8 0x92646472764292a1425121a9927642767694a964a264915495627462a45292a1425121a9a964))).map Grid.toRows)
private def box36647_4_gram430_run8 : Option (Grid 11) := box36647_4_gram430_run8Rows.map Grid.ofRows
private theorem box36647_4_gram430_run8_eq : (box36647_4_gram430_run0.bind (run row36647Orientation.signs 8 0x92646472764292a1425121a9927642767694a964a264915495627462a45292a1425121a9a964)) = box36647_4_gram430_run8 := by decide +kernel

private def box36647_4_gram430_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram430_run8.bind (run row36647Orientation.signs 8 0x92646472764292a1425121a9927642767694a964a264))).map Grid.toRows)
private def box36647_4_gram430_run16 : Option (Grid 11) := box36647_4_gram430_run16Rows.map Grid.ofRows
private theorem box36647_4_gram430_run16_eq : (box36647_4_gram430_run8.bind (run row36647Orientation.signs 8 0x92646472764292a1425121a9927642767694a964a264)) = box36647_4_gram430_run16 := by decide +kernel

private def box36647_4_gram430_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram430_run16.bind (run row36647Orientation.signs 3 0x926464727642))).map Grid.toRows)
private def box36647_4_gram430_run24 : Option (Grid 11) := box36647_4_gram430_run24Rows.map Grid.ofRows
private theorem box36647_4_gram430_run24_eq : (box36647_4_gram430_run16.bind (run row36647Orientation.signs 3 0x926464727642)) = box36647_4_gram430_run24 := by decide +kernel

private theorem box36647_4_gram430_run : box36647_4_gram426_right.bind (run row36647Orientation.signs 27 0x92646472764292a1425121a9927642767694a964a264915495627462a45292a1425121a9a964a264a4524276429692a19154a9649564) = box36647_4_gram430_run24 :=
  run_from_eq row36647Orientation.signs 8 19 0x92646472764292a1425121a9927642767694a964a264915495627462a45292a1425121a9a964a264a4524276429692a19154a9649564 box36647_4_gram430_run0_eq (run_from_eq row36647Orientation.signs 8 11 0x92646472764292a1425121a9927642767694a964a264915495627462a45292a1425121a9a964 box36647_4_gram430_run8_eq (run_from_eq row36647Orientation.signs 8 3 0x92646472764292a1425121a9927642767694a964a264 box36647_4_gram430_run16_eq (box36647_4_gram430_run24_eq)))

def box36647_4_gram430 : Tree 11 := .close 27 0x92646472764292a1425121a9927642767694a964a264915495627462a45292a1425121a9a964a264a4524276429692a19154a9649564
private theorem box36647_4_gram430_checked : box36647_4_gram430.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram426_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram430_run (by decide +kernel)

def box36647_4_gram426 : Tree 11 := .split 13 0x4251215050626052745171a2506260529276a265506276526052 4 6 (-119471492268052) box36647_4_gram427 box36647_4_gram430
private theorem box36647_4_gram426_checked : box36647_4_gram426.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram416_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram426_run box36647_4_gram426_left_eq box36647_4_gram426_right_eq box36647_4_gram427_checked box36647_4_gram430_checked

def box36647_4_gram416 : Tree 11 := .split 0 0x0 5 6 (145103347932143) box36647_4_gram417 box36647_4_gram426
theorem box36647_4_gram416_checked : box36647_4_gram416.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram392_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram416_run box36647_4_gram416_left_eq box36647_4_gram416_right_eq box36647_4_gram417_checked box36647_4_gram426_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
