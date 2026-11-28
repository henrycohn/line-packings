module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.Bounds

/-! # Gram checks for row 17503 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_1_gram896_run : box17503_1_gram895_left.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram895_left :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram895_left

private def box17503_1_gram896_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram895_left 0 0 1 8 (170019590148610) false).map Grid.toRows)
private def box17503_1_gram896_left : Option (Grid 11) := box17503_1_gram896_leftRows.map Grid.ofRows
private theorem box17503_1_gram896_left_eq : splitChild? row17503Orientation.signs box17503_1_gram895_left 0 0 1 8 (170019590148610) false = box17503_1_gram896_left := by decide +kernel

private def box17503_1_gram896_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram895_left 0 0 1 8 (170019590148610) true).map Grid.toRows)
private def box17503_1_gram896_right : Option (Grid 11) := box17503_1_gram896_rightRows.map Grid.ofRows
private theorem box17503_1_gram896_right_eq : splitChild? row17503Orientation.signs box17503_1_gram895_left 0 0 1 8 (170019590148610) true = box17503_1_gram896_right := by decide +kernel

private def box17503_1_gram897_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram896_left.bind (run row17503Orientation.signs 7 0x938184a5918354a151a451a88031))).map Grid.toRows)
private def box17503_1_gram897_run0 : Option (Grid 11) := box17503_1_gram897_run0Rows.map Grid.ofRows
private theorem box17503_1_gram897_run0_eq : (box17503_1_gram896_left.bind (run row17503Orientation.signs 7 0x938184a5918354a151a451a88031)) = box17503_1_gram897_run0 := by decide +kernel

private theorem box17503_1_gram897_run : box17503_1_gram896_left.bind (run row17503Orientation.signs 7 0x938184a5918354a151a451a88031) = box17503_1_gram897_run0 :=
  box17503_1_gram897_run0_eq

private def box17503_1_gram897_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram897_run0 0 0 1 10 (156200421425244) false).map Grid.toRows)
private def box17503_1_gram897_left : Option (Grid 11) := box17503_1_gram897_leftRows.map Grid.ofRows
private theorem box17503_1_gram897_left_eq : splitChild? row17503Orientation.signs box17503_1_gram897_run0 0 0 1 10 (156200421425244) false = box17503_1_gram897_left := by decide +kernel

private def box17503_1_gram897_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram897_run0 0 0 1 10 (156200421425244) true).map Grid.toRows)
private def box17503_1_gram897_right : Option (Grid 11) := box17503_1_gram897_rightRows.map Grid.ofRows
private theorem box17503_1_gram897_right_eq : splitChild? row17503Orientation.signs box17503_1_gram897_run0 0 0 1 10 (156200421425244) true = box17503_1_gram897_right := by decide +kernel

private def box17503_1_gram898_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram897_left.bind (run row17503Orientation.signs 8 0x82a093a8a285a94182a0a285918382a0a28582a0a28582a0a28582a093814381a25151a8918484a140a1a381a081a3719031))).map Grid.toRows)
private def box17503_1_gram898_run0 : Option (Grid 11) := box17503_1_gram898_run0Rows.map Grid.ofRows
private theorem box17503_1_gram898_run0_eq : (box17503_1_gram897_left.bind (run row17503Orientation.signs 8 0x82a093a8a285a94182a0a285918382a0a28582a0a28582a0a28582a093814381a25151a8918484a140a1a381a081a3719031)) = box17503_1_gram898_run0 := by decide +kernel

private def box17503_1_gram898_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram898_run0.bind (run row17503Orientation.signs 8 0x82a093a8a285a94182a0a285918382a0a28582a0a28582a0a28582a093814381a251))).map Grid.toRows)
private def box17503_1_gram898_run8 : Option (Grid 11) := box17503_1_gram898_run8Rows.map Grid.ofRows
private theorem box17503_1_gram898_run8_eq : (box17503_1_gram898_run0.bind (run row17503Orientation.signs 8 0x82a093a8a285a94182a0a285918382a0a28582a0a28582a0a28582a093814381a251)) = box17503_1_gram898_run8 := by decide +kernel

private def box17503_1_gram898_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram898_run8.bind (run row17503Orientation.signs 8 0x82a093a8a285a94182a0a285918382a0a285))).map Grid.toRows)
private def box17503_1_gram898_run16 : Option (Grid 11) := box17503_1_gram898_run16Rows.map Grid.ofRows
private theorem box17503_1_gram898_run16_eq : (box17503_1_gram898_run8.bind (run row17503Orientation.signs 8 0x82a093a8a285a94182a0a285918382a0a285)) = box17503_1_gram898_run16 := by decide +kernel

private def box17503_1_gram898_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram898_run16.bind (run row17503Orientation.signs 1 0x82a0))).map Grid.toRows)
private def box17503_1_gram898_run24 : Option (Grid 11) := box17503_1_gram898_run24Rows.map Grid.ofRows
private theorem box17503_1_gram898_run24_eq : (box17503_1_gram898_run16.bind (run row17503Orientation.signs 1 0x82a0)) = box17503_1_gram898_run24 := by decide +kernel

private theorem box17503_1_gram898_run : box17503_1_gram897_left.bind (run row17503Orientation.signs 25 0x82a093a8a285a94182a0a285918382a0a28582a0a28582a0a28582a093814381a25151a8918484a140a1a381a081a3719031) = box17503_1_gram898_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x82a093a8a285a94182a0a285918382a0a28582a0a28582a0a28582a093814381a25151a8918484a140a1a381a081a3719031 box17503_1_gram898_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x82a093a8a285a94182a0a285918382a0a28582a0a28582a0a28582a093814381a251 box17503_1_gram898_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x82a093a8a285a94182a0a285918382a0a285 box17503_1_gram898_run16_eq (box17503_1_gram898_run24_eq)))

private def box17503_1_gram898_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram898_run24 0 0 8 10 (-26610279301584) false).map Grid.toRows)
private def box17503_1_gram898_left : Option (Grid 11) := box17503_1_gram898_leftRows.map Grid.ofRows
private theorem box17503_1_gram898_left_eq : splitChild? row17503Orientation.signs box17503_1_gram898_run24 0 0 8 10 (-26610279301584) false = box17503_1_gram898_left := by decide +kernel

private def box17503_1_gram898_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram898_run24 0 0 8 10 (-26610279301584) true).map Grid.toRows)
private def box17503_1_gram898_right : Option (Grid 11) := box17503_1_gram898_rightRows.map Grid.ofRows
private theorem box17503_1_gram898_right_eq : splitChild? row17503Orientation.signs box17503_1_gram898_run24 0 0 8 10 (-26610279301584) true = box17503_1_gram898_right := by decide +kernel

private def box17503_1_gram899_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram898_left.bind (run row17503Orientation.signs 8 0x84104098905292a850a89285954354a150a1a94153a851a8a2859183))).map Grid.toRows)
private def box17503_1_gram899_run0 : Option (Grid 11) := box17503_1_gram899_run0Rows.map Grid.ofRows
private theorem box17503_1_gram899_run0_eq : (box17503_1_gram898_left.bind (run row17503Orientation.signs 8 0x84104098905292a850a89285954354a150a1a94153a851a8a2859183)) = box17503_1_gram899_run0 := by decide +kernel

private def box17503_1_gram899_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram899_run0.bind (run row17503Orientation.signs 6 0x84104098905292a850a89285))).map Grid.toRows)
private def box17503_1_gram899_run8 : Option (Grid 11) := box17503_1_gram899_run8Rows.map Grid.ofRows
private theorem box17503_1_gram899_run8_eq : (box17503_1_gram899_run0.bind (run row17503Orientation.signs 6 0x84104098905292a850a89285)) = box17503_1_gram899_run8 := by decide +kernel

private theorem box17503_1_gram899_run : box17503_1_gram898_left.bind (run row17503Orientation.signs 14 0x84104098905292a850a89285954354a150a1a94153a851a8a2859183) = box17503_1_gram899_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x84104098905292a850a89285954354a150a1a94153a851a8a2859183 box17503_1_gram899_run0_eq (box17503_1_gram899_run8_eq)

def box17503_1_gram899 : Tree 11 := .close 14 0x84104098905292a850a89285954354a150a1a94153a851a8a2859183
private theorem box17503_1_gram899_checked : box17503_1_gram899.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram898_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram899_run (by decide +kernel)

private def box17503_1_gram900_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram898_right.bind (run row17503Orientation.signs 8 0x8094905292a850a8a2859285954354a150a1a94182a093a853a851a8918484a140a1a081))).map Grid.toRows)
private def box17503_1_gram900_run0 : Option (Grid 11) := box17503_1_gram900_run0Rows.map Grid.ofRows
private theorem box17503_1_gram900_run0_eq : (box17503_1_gram898_right.bind (run row17503Orientation.signs 8 0x8094905292a850a8a2859285954354a150a1a94182a093a853a851a8918484a140a1a081)) = box17503_1_gram900_run0 := by decide +kernel

private def box17503_1_gram900_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram900_run0.bind (run row17503Orientation.signs 8 0x8094905292a850a8a2859285954354a150a1a941))).map Grid.toRows)
private def box17503_1_gram900_run8 : Option (Grid 11) := box17503_1_gram900_run8Rows.map Grid.ofRows
private theorem box17503_1_gram900_run8_eq : (box17503_1_gram900_run0.bind (run row17503Orientation.signs 8 0x8094905292a850a8a2859285954354a150a1a941)) = box17503_1_gram900_run8 := by decide +kernel

private def box17503_1_gram900_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram900_run8.bind (run row17503Orientation.signs 2 0x80949052))).map Grid.toRows)
private def box17503_1_gram900_run16 : Option (Grid 11) := box17503_1_gram900_run16Rows.map Grid.ofRows
private theorem box17503_1_gram900_run16_eq : (box17503_1_gram900_run8.bind (run row17503Orientation.signs 2 0x80949052)) = box17503_1_gram900_run16 := by decide +kernel

private theorem box17503_1_gram900_run : box17503_1_gram898_right.bind (run row17503Orientation.signs 18 0x8094905292a850a8a2859285954354a150a1a94182a093a853a851a8918484a140a1a081) = box17503_1_gram900_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x8094905292a850a8a2859285954354a150a1a94182a093a853a851a8918484a140a1a081 box17503_1_gram900_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x8094905292a850a8a2859285954354a150a1a941 box17503_1_gram900_run8_eq (box17503_1_gram900_run16_eq))

def box17503_1_gram900 : Tree 11 := .close 18 0x8094905292a850a8a2859285954354a150a1a94182a093a853a851a8918484a140a1a081
private theorem box17503_1_gram900_checked : box17503_1_gram900.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram898_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram900_run (by decide +kernel)

def box17503_1_gram898 : Tree 11 := .split 25 0x82a093a8a285a94182a0a285918382a0a28582a0a28582a0a28582a093814381a25151a8918484a140a1a381a081a3719031 8 10 (-26610279301584) box17503_1_gram899 box17503_1_gram900
private theorem box17503_1_gram898_checked : box17503_1_gram898.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram897_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram898_run box17503_1_gram898_left_eq box17503_1_gram898_right_eq box17503_1_gram899_checked box17503_1_gram900_checked

private def box17503_1_gram901_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram897_right.bind (run row17503Orientation.signs 4 0x84a1a081a0419031))).map Grid.toRows)
private def box17503_1_gram901_run0 : Option (Grid 11) := box17503_1_gram901_run0Rows.map Grid.ofRows
private theorem box17503_1_gram901_run0_eq : (box17503_1_gram897_right.bind (run row17503Orientation.signs 4 0x84a1a081a0419031)) = box17503_1_gram901_run0 := by decide +kernel

private theorem box17503_1_gram901_run : box17503_1_gram897_right.bind (run row17503Orientation.signs 4 0x84a1a081a0419031) = box17503_1_gram901_run0 :=
  box17503_1_gram901_run0_eq

private def box17503_1_gram901_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram901_run0 0 0 8 10 (-26610279301584) false).map Grid.toRows)
private def box17503_1_gram901_left : Option (Grid 11) := box17503_1_gram901_leftRows.map Grid.ofRows
private theorem box17503_1_gram901_left_eq : splitChild? row17503Orientation.signs box17503_1_gram901_run0 0 0 8 10 (-26610279301584) false = box17503_1_gram901_left := by decide +kernel

private def box17503_1_gram901_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram901_run0 0 0 8 10 (-26610279301584) true).map Grid.toRows)
private def box17503_1_gram901_right : Option (Grid 11) := box17503_1_gram901_rightRows.map Grid.ofRows
private theorem box17503_1_gram901_right_eq : splitChild? row17503Orientation.signs box17503_1_gram901_run0 0 0 8 10 (-26610279301584) true = box17503_1_gram901_right := by decide +kernel

private def box17503_1_gram902_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram901_left.bind (run row17503Orientation.signs 8 0x93a8a285a94182a0a28591a4a94182a0a28582a091a4918354a1a25153a851a8a381a941))).map Grid.toRows)
private def box17503_1_gram902_run0 : Option (Grid 11) := box17503_1_gram902_run0Rows.map Grid.ofRows
private theorem box17503_1_gram902_run0_eq : (box17503_1_gram901_left.bind (run row17503Orientation.signs 8 0x93a8a285a94182a0a28591a4a94182a0a28582a091a4918354a1a25153a851a8a381a941)) = box17503_1_gram902_run0 := by decide +kernel

private def box17503_1_gram902_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram902_run0.bind (run row17503Orientation.signs 8 0x93a8a285a94182a0a28591a4a94182a0a28582a0))).map Grid.toRows)
private def box17503_1_gram902_run8 : Option (Grid 11) := box17503_1_gram902_run8Rows.map Grid.ofRows
private theorem box17503_1_gram902_run8_eq : (box17503_1_gram902_run0.bind (run row17503Orientation.signs 8 0x93a8a285a94182a0a28591a4a94182a0a28582a0)) = box17503_1_gram902_run8 := by decide +kernel

private def box17503_1_gram902_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram902_run8.bind (run row17503Orientation.signs 2 0x93a8a285))).map Grid.toRows)
private def box17503_1_gram902_run16 : Option (Grid 11) := box17503_1_gram902_run16Rows.map Grid.ofRows
private theorem box17503_1_gram902_run16_eq : (box17503_1_gram902_run8.bind (run row17503Orientation.signs 2 0x93a8a285)) = box17503_1_gram902_run16 := by decide +kernel

private theorem box17503_1_gram902_run : box17503_1_gram901_left.bind (run row17503Orientation.signs 18 0x93a8a285a94182a0a28591a4a94182a0a28582a091a4918354a1a25153a851a8a381a941) = box17503_1_gram902_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x93a8a285a94182a0a28591a4a94182a0a28582a091a4918354a1a25153a851a8a381a941 box17503_1_gram902_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x93a8a285a94182a0a28591a4a94182a0a28582a0 box17503_1_gram902_run8_eq (box17503_1_gram902_run16_eq))

private def box17503_1_gram902_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram902_run16 0 0 1 8 (157490653191744) false).map Grid.toRows)
private def box17503_1_gram902_left : Option (Grid 11) := box17503_1_gram902_leftRows.map Grid.ofRows
private theorem box17503_1_gram902_left_eq : splitChild? row17503Orientation.signs box17503_1_gram902_run16 0 0 1 8 (157490653191744) false = box17503_1_gram902_left := by decide +kernel

private def box17503_1_gram902_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram902_run16 0 0 1 8 (157490653191744) true).map Grid.toRows)
private def box17503_1_gram902_right : Option (Grid 11) := box17503_1_gram902_rightRows.map Grid.ofRows
private theorem box17503_1_gram902_right_eq : splitChild? row17503Orientation.signs box17503_1_gram902_run16 0 0 1 8 (157490653191744) true = box17503_1_gram902_right := by decide +kernel

private def box17503_1_gram903_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram902_left.bind (run row17503Orientation.signs 8 0x8094409390524381408193a892a890a850a89285a9439543504384a140a1a3814381a081))).map Grid.toRows)
private def box17503_1_gram903_run0 : Option (Grid 11) := box17503_1_gram903_run0Rows.map Grid.ofRows
private theorem box17503_1_gram903_run0_eq : (box17503_1_gram902_left.bind (run row17503Orientation.signs 8 0x8094409390524381408193a892a890a850a89285a9439543504384a140a1a3814381a081)) = box17503_1_gram903_run0 := by decide +kernel

private def box17503_1_gram903_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram903_run0.bind (run row17503Orientation.signs 8 0x8094409390524381408193a892a890a850a89285))).map Grid.toRows)
private def box17503_1_gram903_run8 : Option (Grid 11) := box17503_1_gram903_run8Rows.map Grid.ofRows
private theorem box17503_1_gram903_run8_eq : (box17503_1_gram903_run0.bind (run row17503Orientation.signs 8 0x8094409390524381408193a892a890a850a89285)) = box17503_1_gram903_run8 := by decide +kernel

private def box17503_1_gram903_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram903_run8.bind (run row17503Orientation.signs 2 0x80944093))).map Grid.toRows)
private def box17503_1_gram903_run16 : Option (Grid 11) := box17503_1_gram903_run16Rows.map Grid.ofRows
private theorem box17503_1_gram903_run16_eq : (box17503_1_gram903_run8.bind (run row17503Orientation.signs 2 0x80944093)) = box17503_1_gram903_run16 := by decide +kernel

private theorem box17503_1_gram903_run : box17503_1_gram902_left.bind (run row17503Orientation.signs 18 0x8094409390524381408193a892a890a850a89285a9439543504384a140a1a3814381a081) = box17503_1_gram903_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x8094409390524381408193a892a890a850a89285a9439543504384a140a1a3814381a081 box17503_1_gram903_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x8094409390524381408193a892a890a850a89285 box17503_1_gram903_run8_eq (box17503_1_gram903_run16_eq))

def box17503_1_gram903 : Tree 11 := .close 18 0x8094409390524381408193a892a890a850a89285a9439543504384a140a1a3814381a081
private theorem box17503_1_gram903_checked : box17503_1_gram903.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram902_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram903_run (by decide +kernel)

private def box17503_1_gram904_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram902_right.bind (run row17503Orientation.signs 8 0x809440939052438193a892a890a850a89285a9439543504384a140a1a3814381a0818031))).map Grid.toRows)
private def box17503_1_gram904_run0 : Option (Grid 11) := box17503_1_gram904_run0Rows.map Grid.ofRows
private theorem box17503_1_gram904_run0_eq : (box17503_1_gram902_right.bind (run row17503Orientation.signs 8 0x809440939052438193a892a890a850a89285a9439543504384a140a1a3814381a0818031)) = box17503_1_gram904_run0 := by decide +kernel

private def box17503_1_gram904_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram904_run0.bind (run row17503Orientation.signs 8 0x809440939052438193a892a890a850a89285a943))).map Grid.toRows)
private def box17503_1_gram904_run8 : Option (Grid 11) := box17503_1_gram904_run8Rows.map Grid.ofRows
private theorem box17503_1_gram904_run8_eq : (box17503_1_gram904_run0.bind (run row17503Orientation.signs 8 0x809440939052438193a892a890a850a89285a943)) = box17503_1_gram904_run8 := by decide +kernel

private def box17503_1_gram904_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram904_run8.bind (run row17503Orientation.signs 2 0x80944093))).map Grid.toRows)
private def box17503_1_gram904_run16 : Option (Grid 11) := box17503_1_gram904_run16Rows.map Grid.ofRows
private theorem box17503_1_gram904_run16_eq : (box17503_1_gram904_run8.bind (run row17503Orientation.signs 2 0x80944093)) = box17503_1_gram904_run16 := by decide +kernel

private theorem box17503_1_gram904_run : box17503_1_gram902_right.bind (run row17503Orientation.signs 18 0x809440939052438193a892a890a850a89285a9439543504384a140a1a3814381a0818031) = box17503_1_gram904_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x809440939052438193a892a890a850a89285a9439543504384a140a1a3814381a0818031 box17503_1_gram904_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x809440939052438193a892a890a850a89285a943 box17503_1_gram904_run8_eq (box17503_1_gram904_run16_eq))

def box17503_1_gram904 : Tree 11 := .close 18 0x809440939052438193a892a890a850a89285a9439543504384a140a1a3814381a0818031
private theorem box17503_1_gram904_checked : box17503_1_gram904.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram902_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram904_run (by decide +kernel)

def box17503_1_gram902 : Tree 11 := .split 18 0x93a8a285a94182a0a28591a4a94182a0a28582a091a4918354a1a25153a851a8a381a941 1 8 (157490653191744) box17503_1_gram903 box17503_1_gram904
private theorem box17503_1_gram902_checked : box17503_1_gram902.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram901_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram902_run box17503_1_gram902_left_eq box17503_1_gram902_right_eq box17503_1_gram903_checked box17503_1_gram904_checked

private def box17503_1_gram905_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram901_right.bind (run row17503Orientation.signs 8 0x92a8a94182a0a2859285918382a0a2859543425182a093a854a14381a251a94153a851a8918484a1a381a081))).map Grid.toRows)
private def box17503_1_gram905_run0 : Option (Grid 11) := box17503_1_gram905_run0Rows.map Grid.ofRows
private theorem box17503_1_gram905_run0_eq : (box17503_1_gram901_right.bind (run row17503Orientation.signs 8 0x92a8a94182a0a2859285918382a0a2859543425182a093a854a14381a251a94153a851a8918484a1a381a081)) = box17503_1_gram905_run0 := by decide +kernel

private def box17503_1_gram905_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram905_run0.bind (run row17503Orientation.signs 8 0x92a8a94182a0a2859285918382a0a2859543425182a093a854a14381))).map Grid.toRows)
private def box17503_1_gram905_run8 : Option (Grid 11) := box17503_1_gram905_run8Rows.map Grid.ofRows
private theorem box17503_1_gram905_run8_eq : (box17503_1_gram905_run0.bind (run row17503Orientation.signs 8 0x92a8a94182a0a2859285918382a0a2859543425182a093a854a14381)) = box17503_1_gram905_run8 := by decide +kernel

private def box17503_1_gram905_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram905_run8.bind (run row17503Orientation.signs 6 0x92a8a94182a0a28592859183))).map Grid.toRows)
private def box17503_1_gram905_run16 : Option (Grid 11) := box17503_1_gram905_run16Rows.map Grid.ofRows
private theorem box17503_1_gram905_run16_eq : (box17503_1_gram905_run8.bind (run row17503Orientation.signs 6 0x92a8a94182a0a28592859183)) = box17503_1_gram905_run16 := by decide +kernel

private theorem box17503_1_gram905_run : box17503_1_gram901_right.bind (run row17503Orientation.signs 22 0x92a8a94182a0a2859285918382a0a2859543425182a093a854a14381a251a94153a851a8918484a1a381a081) = box17503_1_gram905_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x92a8a94182a0a2859285918382a0a2859543425182a093a854a14381a251a94153a851a8918484a1a381a081 box17503_1_gram905_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x92a8a94182a0a2859285918382a0a2859543425182a093a854a14381 box17503_1_gram905_run8_eq (box17503_1_gram905_run16_eq))

private def box17503_1_gram905_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram905_run16 0 0 1 8 (157490653191744) false).map Grid.toRows)
private def box17503_1_gram905_left : Option (Grid 11) := box17503_1_gram905_leftRows.map Grid.ofRows
private theorem box17503_1_gram905_left_eq : splitChild? row17503Orientation.signs box17503_1_gram905_run16 0 0 1 8 (157490653191744) false = box17503_1_gram905_left := by decide +kernel

private def box17503_1_gram905_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram905_run16 0 0 1 8 (157490653191744) true).map Grid.toRows)
private def box17503_1_gram905_right : Option (Grid 11) := box17503_1_gram905_rightRows.map Grid.ofRows
private theorem box17503_1_gram905_right_eq : splitChild? row17503Orientation.signs box17503_1_gram905_run16 0 0 1 8 (157490653191744) true = box17503_1_gram905_right := by decide +kernel

private def box17503_1_gram906_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram905_left.bind (run row17503Orientation.signs 8 0x93213240213032a993a842989184a94384a140a1a3814381a081))).map Grid.toRows)
private def box17503_1_gram906_run0 : Option (Grid 11) := box17503_1_gram906_run0Rows.map Grid.ofRows
private theorem box17503_1_gram906_run0_eq : (box17503_1_gram905_left.bind (run row17503Orientation.signs 8 0x93213240213032a993a842989184a94384a140a1a3814381a081)) = box17503_1_gram906_run0 := by decide +kernel

private def box17503_1_gram906_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram906_run0.bind (run row17503Orientation.signs 5 0x93213240213032a993a8))).map Grid.toRows)
private def box17503_1_gram906_run8 : Option (Grid 11) := box17503_1_gram906_run8Rows.map Grid.ofRows
private theorem box17503_1_gram906_run8_eq : (box17503_1_gram906_run0.bind (run row17503Orientation.signs 5 0x93213240213032a993a8)) = box17503_1_gram906_run8 := by decide +kernel

private theorem box17503_1_gram906_run : box17503_1_gram905_left.bind (run row17503Orientation.signs 13 0x93213240213032a993a842989184a94384a140a1a3814381a081) = box17503_1_gram906_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x93213240213032a993a842989184a94384a140a1a3814381a081 box17503_1_gram906_run0_eq (box17503_1_gram906_run8_eq)

def box17503_1_gram906 : Tree 11 := .close 13 0x93213240213032a993a842989184a94384a140a1a3814381a081
private theorem box17503_1_gram906_checked : box17503_1_gram906.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram905_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram906_run (by decide +kernel)

private def box17503_1_gram907_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram905_right.bind (run row17503Orientation.signs 8 0x932132903240213032a993a892a891a890a8429892859183a9439543905284a1a3814381a081508140818031))).map Grid.toRows)
private def box17503_1_gram907_run0 : Option (Grid 11) := box17503_1_gram907_run0Rows.map Grid.ofRows
private theorem box17503_1_gram907_run0_eq : (box17503_1_gram905_right.bind (run row17503Orientation.signs 8 0x932132903240213032a993a892a891a890a8429892859183a9439543905284a1a3814381a081508140818031)) = box17503_1_gram907_run0 := by decide +kernel

private def box17503_1_gram907_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram907_run0.bind (run row17503Orientation.signs 8 0x932132903240213032a993a892a891a890a8429892859183a9439543))).map Grid.toRows)
private def box17503_1_gram907_run8 : Option (Grid 11) := box17503_1_gram907_run8Rows.map Grid.ofRows
private theorem box17503_1_gram907_run8_eq : (box17503_1_gram907_run0.bind (run row17503Orientation.signs 8 0x932132903240213032a993a892a891a890a8429892859183a9439543)) = box17503_1_gram907_run8 := by decide +kernel

private def box17503_1_gram907_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram907_run8.bind (run row17503Orientation.signs 6 0x932132903240213032a993a8))).map Grid.toRows)
private def box17503_1_gram907_run16 : Option (Grid 11) := box17503_1_gram907_run16Rows.map Grid.ofRows
private theorem box17503_1_gram907_run16_eq : (box17503_1_gram907_run8.bind (run row17503Orientation.signs 6 0x932132903240213032a993a8)) = box17503_1_gram907_run16 := by decide +kernel

private theorem box17503_1_gram907_run : box17503_1_gram905_right.bind (run row17503Orientation.signs 22 0x932132903240213032a993a892a891a890a8429892859183a9439543905284a1a3814381a081508140818031) = box17503_1_gram907_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x932132903240213032a993a892a891a890a8429892859183a9439543905284a1a3814381a081508140818031 box17503_1_gram907_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x932132903240213032a993a892a891a890a8429892859183a9439543 box17503_1_gram907_run8_eq (box17503_1_gram907_run16_eq))

def box17503_1_gram907 : Tree 11 := .close 22 0x932132903240213032a993a892a891a890a8429892859183a9439543905284a1a3814381a081508140818031
private theorem box17503_1_gram907_checked : box17503_1_gram907.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram905_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram907_run (by decide +kernel)

def box17503_1_gram905 : Tree 11 := .split 22 0x92a8a94182a0a2859285918382a0a2859543425182a093a854a14381a251a94153a851a8918484a1a381a081 1 8 (157490653191744) box17503_1_gram906 box17503_1_gram907
private theorem box17503_1_gram905_checked : box17503_1_gram905.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram901_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram905_run box17503_1_gram905_left_eq box17503_1_gram905_right_eq box17503_1_gram906_checked box17503_1_gram907_checked

def box17503_1_gram901 : Tree 11 := .split 4 0x84a1a081a0419031 8 10 (-26610279301584) box17503_1_gram902 box17503_1_gram905
private theorem box17503_1_gram901_checked : box17503_1_gram901.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram897_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram901_run box17503_1_gram901_left_eq box17503_1_gram901_right_eq box17503_1_gram902_checked box17503_1_gram905_checked

def box17503_1_gram897 : Tree 11 := .split 7 0x938184a5918354a151a451a88031 1 10 (156200421425244) box17503_1_gram898 box17503_1_gram901
private theorem box17503_1_gram897_checked : box17503_1_gram897.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram896_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram897_run box17503_1_gram897_left_eq box17503_1_gram897_right_eq box17503_1_gram898_checked box17503_1_gram901_checked

private def box17503_1_gram908_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram896_right.bind (run row17503Orientation.signs 4 0x51a4938151a89183))).map Grid.toRows)
private def box17503_1_gram908_run0 : Option (Grid 11) := box17503_1_gram908_run0Rows.map Grid.ofRows
private theorem box17503_1_gram908_run0_eq : (box17503_1_gram896_right.bind (run row17503Orientation.signs 4 0x51a4938151a89183)) = box17503_1_gram908_run0 := by decide +kernel

private theorem box17503_1_gram908_run : box17503_1_gram896_right.bind (run row17503Orientation.signs 4 0x51a4938151a89183) = box17503_1_gram908_run0 :=
  box17503_1_gram908_run0_eq

private def box17503_1_gram908_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram908_run0 0 0 1 10 (156200421425244) false).map Grid.toRows)
private def box17503_1_gram908_left : Option (Grid 11) := box17503_1_gram908_leftRows.map Grid.ofRows
private theorem box17503_1_gram908_left_eq : splitChild? row17503Orientation.signs box17503_1_gram908_run0 0 0 1 10 (156200421425244) false = box17503_1_gram908_left := by decide +kernel

private def box17503_1_gram908_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram908_run0 0 0 1 10 (156200421425244) true).map Grid.toRows)
private def box17503_1_gram908_right : Option (Grid 11) := box17503_1_gram908_rightRows.map Grid.ofRows
private theorem box17503_1_gram908_right_eq : splitChild? row17503Orientation.signs box17503_1_gram908_run0 0 0 1 10 (156200421425244) true = box17503_1_gram908_right := by decide +kernel

private def box17503_1_gram909_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram908_left.bind (run row17503Orientation.signs 5 0x438184a184a554a1a371))).map Grid.toRows)
private def box17503_1_gram909_run0 : Option (Grid 11) := box17503_1_gram909_run0Rows.map Grid.ofRows
private theorem box17503_1_gram909_run0_eq : (box17503_1_gram908_left.bind (run row17503Orientation.signs 5 0x438184a184a554a1a371)) = box17503_1_gram909_run0 := by decide +kernel

private theorem box17503_1_gram909_run : box17503_1_gram908_left.bind (run row17503Orientation.signs 5 0x438184a184a554a1a371) = box17503_1_gram909_run0 :=
  box17503_1_gram909_run0_eq

private def box17503_1_gram909_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram909_run0 0 0 8 10 (-26610279301584) false).map Grid.toRows)
private def box17503_1_gram909_left : Option (Grid 11) := box17503_1_gram909_leftRows.map Grid.ofRows
private theorem box17503_1_gram909_left_eq : splitChild? row17503Orientation.signs box17503_1_gram909_run0 0 0 8 10 (-26610279301584) false = box17503_1_gram909_left := by decide +kernel

private def box17503_1_gram909_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram909_run0 0 0 8 10 (-26610279301584) true).map Grid.toRows)
private def box17503_1_gram909_right : Option (Grid 11) := box17503_1_gram909_rightRows.map Grid.ofRows
private theorem box17503_1_gram909_right_eq : splitChild? row17503Orientation.signs box17503_1_gram909_run0 0 0 8 10 (-26610279301584) true = box17503_1_gram909_right := by decide +kernel

private def box17503_1_gram910_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram909_left.bind (run row17503Orientation.signs 8 0x91a4918393a8a94191a49183a985954354a193a8a94191a451a4918354a193a8a94153a851a891a49183))).map Grid.toRows)
private def box17503_1_gram910_run0 : Option (Grid 11) := box17503_1_gram910_run0Rows.map Grid.ofRows
private theorem box17503_1_gram910_run0_eq : (box17503_1_gram909_left.bind (run row17503Orientation.signs 8 0x91a4918393a8a94191a49183a985954354a193a8a94191a451a4918354a193a8a94153a851a891a49183)) = box17503_1_gram910_run0 := by decide +kernel

private def box17503_1_gram910_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram910_run0.bind (run row17503Orientation.signs 8 0x91a4918393a8a94191a49183a985954354a193a8a94191a451a4))).map Grid.toRows)
private def box17503_1_gram910_run8 : Option (Grid 11) := box17503_1_gram910_run8Rows.map Grid.ofRows
private theorem box17503_1_gram910_run8_eq : (box17503_1_gram910_run0.bind (run row17503Orientation.signs 8 0x91a4918393a8a94191a49183a985954354a193a8a94191a451a4)) = box17503_1_gram910_run8 := by decide +kernel

private def box17503_1_gram910_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram910_run8.bind (run row17503Orientation.signs 5 0x91a4918393a8a94191a4))).map Grid.toRows)
private def box17503_1_gram910_run16 : Option (Grid 11) := box17503_1_gram910_run16Rows.map Grid.ofRows
private theorem box17503_1_gram910_run16_eq : (box17503_1_gram910_run8.bind (run row17503Orientation.signs 5 0x91a4918393a8a94191a4)) = box17503_1_gram910_run16 := by decide +kernel

private theorem box17503_1_gram910_run : box17503_1_gram909_left.bind (run row17503Orientation.signs 21 0x91a4918393a8a94191a49183a985954354a193a8a94191a451a4918354a193a8a94153a851a891a49183) = box17503_1_gram910_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x91a4918393a8a94191a49183a985954354a193a8a94191a451a4918354a193a8a94153a851a891a49183 box17503_1_gram910_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x91a4918393a8a94191a49183a985954354a193a8a94191a451a4 box17503_1_gram910_run8_eq (box17503_1_gram910_run16_eq))

private def box17503_1_gram910_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram910_run16 0 0 1 8 (182548527105476) false).map Grid.toRows)
private def box17503_1_gram910_left : Option (Grid 11) := box17503_1_gram910_leftRows.map Grid.ofRows
private theorem box17503_1_gram910_left_eq : splitChild? row17503Orientation.signs box17503_1_gram910_run16 0 0 1 8 (182548527105476) false = box17503_1_gram910_left := by decide +kernel

private def box17503_1_gram910_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram910_run16 0 0 1 8 (182548527105476) true).map Grid.toRows)
private def box17503_1_gram910_right : Option (Grid 11) := box17503_1_gram910_rightRows.map Grid.ofRows
private theorem box17503_1_gram910_right_eq : splitChild? row17503Orientation.signs box17503_1_gram910_run16 0 0 1 8 (182548527105476) true = box17503_1_gram910_right := by decide +kernel

private def box17503_1_gram911_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram910_left.bind (run row17503Orientation.signs 8 0x841040988493905292a1a251215095a893a851a850a8a9859543504384a140a1a3814381a081a94190318031))).map Grid.toRows)
private def box17503_1_gram911_run0 : Option (Grid 11) := box17503_1_gram911_run0Rows.map Grid.ofRows
private theorem box17503_1_gram911_run0_eq : (box17503_1_gram910_left.bind (run row17503Orientation.signs 8 0x841040988493905292a1a251215095a893a851a850a8a9859543504384a140a1a3814381a081a94190318031)) = box17503_1_gram911_run0 := by decide +kernel

private def box17503_1_gram911_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram911_run0.bind (run row17503Orientation.signs 8 0x841040988493905292a1a251215095a893a851a850a8a98595435043))).map Grid.toRows)
private def box17503_1_gram911_run8 : Option (Grid 11) := box17503_1_gram911_run8Rows.map Grid.ofRows
private theorem box17503_1_gram911_run8_eq : (box17503_1_gram911_run0.bind (run row17503Orientation.signs 8 0x841040988493905292a1a251215095a893a851a850a8a98595435043)) = box17503_1_gram911_run8 := by decide +kernel

private def box17503_1_gram911_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram911_run8.bind (run row17503Orientation.signs 6 0x841040988493905292a1a251))).map Grid.toRows)
private def box17503_1_gram911_run16 : Option (Grid 11) := box17503_1_gram911_run16Rows.map Grid.ofRows
private theorem box17503_1_gram911_run16_eq : (box17503_1_gram911_run8.bind (run row17503Orientation.signs 6 0x841040988493905292a1a251)) = box17503_1_gram911_run16 := by decide +kernel

private theorem box17503_1_gram911_run : box17503_1_gram910_left.bind (run row17503Orientation.signs 22 0x841040988493905292a1a251215095a893a851a850a8a9859543504384a140a1a3814381a081a94190318031) = box17503_1_gram911_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x841040988493905292a1a251215095a893a851a850a8a9859543504384a140a1a3814381a081a94190318031 box17503_1_gram911_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x841040988493905292a1a251215095a893a851a850a8a98595435043 box17503_1_gram911_run8_eq (box17503_1_gram911_run16_eq))

def box17503_1_gram911 : Tree 11 := .close 22 0x841040988493905292a1a251215095a893a851a850a8a9859543504384a140a1a3814381a081a94190318031
private theorem box17503_1_gram911_checked : box17503_1_gram911.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram910_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram911_run (by decide +kernel)

private def box17503_1_gram912_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram910_right.bind (run row17503Orientation.signs 8 0x931093a891a49183905292a1a251a9419031215095a893a851a850a8a98591a49183a943954350a1a3814381a0818031))).map Grid.toRows)
private def box17503_1_gram912_run0 : Option (Grid 11) := box17503_1_gram912_run0Rows.map Grid.ofRows
private theorem box17503_1_gram912_run0_eq : (box17503_1_gram910_right.bind (run row17503Orientation.signs 8 0x931093a891a49183905292a1a251a9419031215095a893a851a850a8a98591a49183a943954350a1a3814381a0818031)) = box17503_1_gram912_run0 := by decide +kernel

private def box17503_1_gram912_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram912_run0.bind (run row17503Orientation.signs 8 0x931093a891a49183905292a1a251a9419031215095a893a851a850a8a98591a4))).map Grid.toRows)
private def box17503_1_gram912_run8 : Option (Grid 11) := box17503_1_gram912_run8Rows.map Grid.ofRows
private theorem box17503_1_gram912_run8_eq : (box17503_1_gram912_run0.bind (run row17503Orientation.signs 8 0x931093a891a49183905292a1a251a9419031215095a893a851a850a8a98591a4)) = box17503_1_gram912_run8 := by decide +kernel

private def box17503_1_gram912_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram912_run8.bind (run row17503Orientation.signs 8 0x931093a891a49183905292a1a251a941))).map Grid.toRows)
private def box17503_1_gram912_run16 : Option (Grid 11) := box17503_1_gram912_run16Rows.map Grid.ofRows
private theorem box17503_1_gram912_run16_eq : (box17503_1_gram912_run8.bind (run row17503Orientation.signs 8 0x931093a891a49183905292a1a251a941)) = box17503_1_gram912_run16 := by decide +kernel

private theorem box17503_1_gram912_run : box17503_1_gram910_right.bind (run row17503Orientation.signs 24 0x931093a891a49183905292a1a251a9419031215095a893a851a850a8a98591a49183a943954350a1a3814381a0818031) = box17503_1_gram912_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x931093a891a49183905292a1a251a9419031215095a893a851a850a8a98591a49183a943954350a1a3814381a0818031 box17503_1_gram912_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x931093a891a49183905292a1a251a9419031215095a893a851a850a8a98591a4 box17503_1_gram912_run8_eq (box17503_1_gram912_run16_eq))

def box17503_1_gram912 : Tree 11 := .close 24 0x931093a891a49183905292a1a251a9419031215095a893a851a850a8a98591a49183a943954350a1a3814381a0818031
private theorem box17503_1_gram912_checked : box17503_1_gram912.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram910_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram912_run (by decide +kernel)

def box17503_1_gram910 : Tree 11 := .split 21 0x91a4918393a8a94191a49183a985954354a193a8a94191a451a4918354a193a8a94153a851a891a49183 1 8 (182548527105476) box17503_1_gram911 box17503_1_gram912
private theorem box17503_1_gram910_checked : box17503_1_gram910.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram909_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram910_run box17503_1_gram910_left_eq box17503_1_gram910_right_eq box17503_1_gram911_checked box17503_1_gram912_checked

private def box17503_1_gram913_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram909_right.bind (run row17503Orientation.signs 8 0x93a8a251a94151a4918354a151a8a3819031))).map Grid.toRows)
private def box17503_1_gram913_run0 : Option (Grid 11) := box17503_1_gram913_run0Rows.map Grid.ofRows
private theorem box17503_1_gram913_run0_eq : (box17503_1_gram909_right.bind (run row17503Orientation.signs 8 0x93a8a251a94151a4918354a151a8a3819031)) = box17503_1_gram913_run0 := by decide +kernel

private def box17503_1_gram913_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram913_run0.bind (run row17503Orientation.signs 1 0x93a8))).map Grid.toRows)
private def box17503_1_gram913_run8 : Option (Grid 11) := box17503_1_gram913_run8Rows.map Grid.ofRows
private theorem box17503_1_gram913_run8_eq : (box17503_1_gram913_run0.bind (run row17503Orientation.signs 1 0x93a8)) = box17503_1_gram913_run8 := by decide +kernel

private theorem box17503_1_gram913_run : box17503_1_gram909_right.bind (run row17503Orientation.signs 9 0x93a8a251a94151a4918354a151a8a3819031) = box17503_1_gram913_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x93a8a251a94151a4918354a151a8a3819031 box17503_1_gram913_run0_eq (box17503_1_gram913_run8_eq)

private def box17503_1_gram913_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram913_run8 0 0 1 8 (182548527105476) false).map Grid.toRows)
private def box17503_1_gram913_left : Option (Grid 11) := box17503_1_gram913_leftRows.map Grid.ofRows
private theorem box17503_1_gram913_left_eq : splitChild? row17503Orientation.signs box17503_1_gram913_run8 0 0 1 8 (182548527105476) false = box17503_1_gram913_left := by decide +kernel

private def box17503_1_gram913_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram913_run8 0 0 1 8 (182548527105476) true).map Grid.toRows)
private def box17503_1_gram913_right : Option (Grid 11) := box17503_1_gram913_rightRows.map Grid.ofRows
private theorem box17503_1_gram913_right_eq : splitChild? row17503Orientation.signs box17503_1_gram913_run8 0 0 1 8 (182548527105476) true = box17503_1_gram913_right := by decide +kernel

private def box17503_1_gram914_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram913_left.bind (run row17503Orientation.signs 8 0x905290a89285954354a14381a94182a093a853a851a850a89184918384a1a381a08150818031))).map Grid.toRows)
private def box17503_1_gram914_run0 : Option (Grid 11) := box17503_1_gram914_run0Rows.map Grid.ofRows
private theorem box17503_1_gram914_run0_eq : (box17503_1_gram913_left.bind (run row17503Orientation.signs 8 0x905290a89285954354a14381a94182a093a853a851a850a89184918384a1a381a08150818031)) = box17503_1_gram914_run0 := by decide +kernel

private def box17503_1_gram914_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram914_run0.bind (run row17503Orientation.signs 8 0x905290a89285954354a14381a94182a093a853a851a8))).map Grid.toRows)
private def box17503_1_gram914_run8 : Option (Grid 11) := box17503_1_gram914_run8Rows.map Grid.ofRows
private theorem box17503_1_gram914_run8_eq : (box17503_1_gram914_run0.bind (run row17503Orientation.signs 8 0x905290a89285954354a14381a94182a093a853a851a8)) = box17503_1_gram914_run8 := by decide +kernel

private def box17503_1_gram914_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram914_run8.bind (run row17503Orientation.signs 3 0x905290a89285))).map Grid.toRows)
private def box17503_1_gram914_run16 : Option (Grid 11) := box17503_1_gram914_run16Rows.map Grid.ofRows
private theorem box17503_1_gram914_run16_eq : (box17503_1_gram914_run8.bind (run row17503Orientation.signs 3 0x905290a89285)) = box17503_1_gram914_run16 := by decide +kernel

private theorem box17503_1_gram914_run : box17503_1_gram913_left.bind (run row17503Orientation.signs 19 0x905290a89285954354a14381a94182a093a853a851a850a89184918384a1a381a08150818031) = box17503_1_gram914_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x905290a89285954354a14381a94182a093a853a851a850a89184918384a1a381a08150818031 box17503_1_gram914_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x905290a89285954354a14381a94182a093a853a851a8 box17503_1_gram914_run8_eq (box17503_1_gram914_run16_eq))

def box17503_1_gram914 : Tree 11 := .close 19 0x905290a89285954354a14381a94182a093a853a851a850a89184918384a1a381a08150818031
private theorem box17503_1_gram914_checked : box17503_1_gram914.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram913_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram914_run (by decide +kernel)

private def box17503_1_gram915_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram913_right.bind (run row17503Orientation.signs 8 0x809484934093905295a89285954354a182a093a853a851a890a850a8a94384a140a1a3814381a08150818031))).map Grid.toRows)
private def box17503_1_gram915_run0 : Option (Grid 11) := box17503_1_gram915_run0Rows.map Grid.ofRows
private theorem box17503_1_gram915_run0_eq : (box17503_1_gram913_right.bind (run row17503Orientation.signs 8 0x809484934093905295a89285954354a182a093a853a851a890a850a8a94384a140a1a3814381a08150818031)) = box17503_1_gram915_run0 := by decide +kernel

private def box17503_1_gram915_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram915_run0.bind (run row17503Orientation.signs 8 0x809484934093905295a89285954354a182a093a853a851a890a850a8))).map Grid.toRows)
private def box17503_1_gram915_run8 : Option (Grid 11) := box17503_1_gram915_run8Rows.map Grid.ofRows
private theorem box17503_1_gram915_run8_eq : (box17503_1_gram915_run0.bind (run row17503Orientation.signs 8 0x809484934093905295a89285954354a182a093a853a851a890a850a8)) = box17503_1_gram915_run8 := by decide +kernel

private def box17503_1_gram915_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram915_run8.bind (run row17503Orientation.signs 6 0x809484934093905295a89285))).map Grid.toRows)
private def box17503_1_gram915_run16 : Option (Grid 11) := box17503_1_gram915_run16Rows.map Grid.ofRows
private theorem box17503_1_gram915_run16_eq : (box17503_1_gram915_run8.bind (run row17503Orientation.signs 6 0x809484934093905295a89285)) = box17503_1_gram915_run16 := by decide +kernel

private theorem box17503_1_gram915_run : box17503_1_gram913_right.bind (run row17503Orientation.signs 22 0x809484934093905295a89285954354a182a093a853a851a890a850a8a94384a140a1a3814381a08150818031) = box17503_1_gram915_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x809484934093905295a89285954354a182a093a853a851a890a850a8a94384a140a1a3814381a08150818031 box17503_1_gram915_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x809484934093905295a89285954354a182a093a853a851a890a850a8 box17503_1_gram915_run8_eq (box17503_1_gram915_run16_eq))

def box17503_1_gram915 : Tree 11 := .close 22 0x809484934093905295a89285954354a182a093a853a851a890a850a8a94384a140a1a3814381a08150818031
private theorem box17503_1_gram915_checked : box17503_1_gram915.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram913_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram915_run (by decide +kernel)

def box17503_1_gram913 : Tree 11 := .split 9 0x93a8a251a94151a4918354a151a8a3819031 1 8 (182548527105476) box17503_1_gram914 box17503_1_gram915
private theorem box17503_1_gram913_checked : box17503_1_gram913.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram909_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram913_run box17503_1_gram913_left_eq box17503_1_gram913_right_eq box17503_1_gram914_checked box17503_1_gram915_checked

def box17503_1_gram909 : Tree 11 := .split 5 0x438184a184a554a1a371 8 10 (-26610279301584) box17503_1_gram910 box17503_1_gram913
private theorem box17503_1_gram909_checked : box17503_1_gram909.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram908_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram909_run box17503_1_gram909_left_eq box17503_1_gram909_right_eq box17503_1_gram910_checked box17503_1_gram913_checked

private def box17503_1_gram916_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram908_right.bind (run row17503Orientation.signs 8 0x918393a851a454a14381a94151a884a591a451a4918354a1a371a941))).map Grid.toRows)
private def box17503_1_gram916_run0 : Option (Grid 11) := box17503_1_gram916_run0Rows.map Grid.ofRows
private theorem box17503_1_gram916_run0_eq : (box17503_1_gram908_right.bind (run row17503Orientation.signs 8 0x918393a851a454a14381a94151a884a591a451a4918354a1a371a941)) = box17503_1_gram916_run0 := by decide +kernel

private def box17503_1_gram916_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram916_run0.bind (run row17503Orientation.signs 6 0x918393a851a454a14381a941))).map Grid.toRows)
private def box17503_1_gram916_run8 : Option (Grid 11) := box17503_1_gram916_run8Rows.map Grid.ofRows
private theorem box17503_1_gram916_run8_eq : (box17503_1_gram916_run0.bind (run row17503Orientation.signs 6 0x918393a851a454a14381a941)) = box17503_1_gram916_run8 := by decide +kernel

private theorem box17503_1_gram916_run : box17503_1_gram908_right.bind (run row17503Orientation.signs 14 0x918393a851a454a14381a94151a884a591a451a4918354a1a371a941) = box17503_1_gram916_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x918393a851a454a14381a94151a884a591a451a4918354a1a371a941 box17503_1_gram916_run0_eq (box17503_1_gram916_run8_eq)

private def box17503_1_gram916_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram916_run8 0 0 8 10 (-26610279301584) false).map Grid.toRows)
private def box17503_1_gram916_left : Option (Grid 11) := box17503_1_gram916_leftRows.map Grid.ofRows
private theorem box17503_1_gram916_left_eq : splitChild? row17503Orientation.signs box17503_1_gram916_run8 0 0 8 10 (-26610279301584) false = box17503_1_gram916_left := by decide +kernel

private def box17503_1_gram916_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram916_run8 0 0 8 10 (-26610279301584) true).map Grid.toRows)
private def box17503_1_gram916_right : Option (Grid 11) := box17503_1_gram916_rightRows.map Grid.ofRows
private theorem box17503_1_gram916_right_eq : splitChild? row17503Orientation.signs box17503_1_gram916_run8 0 0 8 10 (-26610279301584) true = box17503_1_gram916_right := by decide +kernel

private def box17503_1_gram917_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram916_left.bind (run row17503Orientation.signs 8 0x931093a891a49052a9419031913095a893a892a850989052a3915081a941903195a88295928591a451a4a94195a882a5a9859183954354a1a251a94193a853a851a891a4a941))).map Grid.toRows)
private def box17503_1_gram917_run0 : Option (Grid 11) := box17503_1_gram917_run0Rows.map Grid.ofRows
private theorem box17503_1_gram917_run0_eq : (box17503_1_gram916_left.bind (run row17503Orientation.signs 8 0x931093a891a49052a9419031913095a893a892a850989052a3915081a941903195a88295928591a451a4a94195a882a5a9859183954354a1a251a94193a853a851a891a4a941)) = box17503_1_gram917_run0 := by decide +kernel

private def box17503_1_gram917_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram917_run0.bind (run row17503Orientation.signs 8 0x931093a891a49052a9419031913095a893a892a850989052a3915081a941903195a88295928591a451a4a94195a882a5a98591839543))).map Grid.toRows)
private def box17503_1_gram917_run8 : Option (Grid 11) := box17503_1_gram917_run8Rows.map Grid.ofRows
private theorem box17503_1_gram917_run8_eq : (box17503_1_gram917_run0.bind (run row17503Orientation.signs 8 0x931093a891a49052a9419031913095a893a892a850989052a3915081a941903195a88295928591a451a4a94195a882a5a98591839543)) = box17503_1_gram917_run8 := by decide +kernel

private def box17503_1_gram917_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram917_run8.bind (run row17503Orientation.signs 8 0x931093a891a49052a9419031913095a893a892a850989052a3915081a941903195a882959285))).map Grid.toRows)
private def box17503_1_gram917_run16 : Option (Grid 11) := box17503_1_gram917_run16Rows.map Grid.ofRows
private theorem box17503_1_gram917_run16_eq : (box17503_1_gram917_run8.bind (run row17503Orientation.signs 8 0x931093a891a49052a9419031913095a893a892a850989052a3915081a941903195a882959285)) = box17503_1_gram917_run16 := by decide +kernel

private def box17503_1_gram917_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram917_run16.bind (run row17503Orientation.signs 8 0x931093a891a49052a9419031913095a893a892a85098))).map Grid.toRows)
private def box17503_1_gram917_run24 : Option (Grid 11) := box17503_1_gram917_run24Rows.map Grid.ofRows
private theorem box17503_1_gram917_run24_eq : (box17503_1_gram917_run16.bind (run row17503Orientation.signs 8 0x931093a891a49052a9419031913095a893a892a85098)) = box17503_1_gram917_run24 := by decide +kernel

private def box17503_1_gram917_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram917_run24.bind (run row17503Orientation.signs 3 0x931093a891a4))).map Grid.toRows)
private def box17503_1_gram917_run32 : Option (Grid 11) := box17503_1_gram917_run32Rows.map Grid.ofRows
private theorem box17503_1_gram917_run32_eq : (box17503_1_gram917_run24.bind (run row17503Orientation.signs 3 0x931093a891a4)) = box17503_1_gram917_run32 := by decide +kernel

private theorem box17503_1_gram917_run : box17503_1_gram916_left.bind (run row17503Orientation.signs 35 0x931093a891a49052a9419031913095a893a892a850989052a3915081a941903195a88295928591a451a4a94195a882a5a9859183954354a1a251a94193a853a851a891a4a941) = box17503_1_gram917_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x931093a891a49052a9419031913095a893a892a850989052a3915081a941903195a88295928591a451a4a94195a882a5a9859183954354a1a251a94193a853a851a891a4a941 box17503_1_gram917_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x931093a891a49052a9419031913095a893a892a850989052a3915081a941903195a88295928591a451a4a94195a882a5a98591839543 box17503_1_gram917_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x931093a891a49052a9419031913095a893a892a850989052a3915081a941903195a882959285 box17503_1_gram917_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x931093a891a49052a9419031913095a893a892a85098 box17503_1_gram917_run24_eq (box17503_1_gram917_run32_eq))))

def box17503_1_gram917 : Tree 11 := .close 35 0x931093a891a49052a9419031913095a893a892a850989052a3915081a941903195a88295928591a451a4a94195a882a5a9859183954354a1a251a94193a853a851a891a4a941
private theorem box17503_1_gram917_checked : box17503_1_gram917.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram916_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram917_run (by decide +kernel)

private def box17503_1_gram918_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram916_right.bind (run row17503Orientation.signs 8 0x51a454a1a25193a851a454a1a94153a851a891a484a1a941))).map Grid.toRows)
private def box17503_1_gram918_run0 : Option (Grid 11) := box17503_1_gram918_run0Rows.map Grid.ofRows
private theorem box17503_1_gram918_run0_eq : (box17503_1_gram916_right.bind (run row17503Orientation.signs 8 0x51a454a1a25193a851a454a1a94153a851a891a484a1a941)) = box17503_1_gram918_run0 := by decide +kernel

private def box17503_1_gram918_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram918_run0.bind (run row17503Orientation.signs 4 0x51a454a1a25193a8))).map Grid.toRows)
private def box17503_1_gram918_run8 : Option (Grid 11) := box17503_1_gram918_run8Rows.map Grid.ofRows
private theorem box17503_1_gram918_run8_eq : (box17503_1_gram918_run0.bind (run row17503Orientation.signs 4 0x51a454a1a25193a8)) = box17503_1_gram918_run8 := by decide +kernel

private theorem box17503_1_gram918_run : box17503_1_gram916_right.bind (run row17503Orientation.signs 12 0x51a454a1a25193a851a454a1a94153a851a891a484a1a941) = box17503_1_gram918_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x51a454a1a25193a851a454a1a94153a851a891a484a1a941 box17503_1_gram918_run0_eq (box17503_1_gram918_run8_eq)

private def box17503_1_gram918_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram918_run8 0 0 1 8 (182548527105476) false).map Grid.toRows)
private def box17503_1_gram918_left : Option (Grid 11) := box17503_1_gram918_leftRows.map Grid.ofRows
private theorem box17503_1_gram918_left_eq : splitChild? row17503Orientation.signs box17503_1_gram918_run8 0 0 1 8 (182548527105476) false = box17503_1_gram918_left := by decide +kernel

private def box17503_1_gram918_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram918_run8 0 0 1 8 (182548527105476) true).map Grid.toRows)
private def box17503_1_gram918_right : Option (Grid 11) := box17503_1_gram918_rightRows.map Grid.ofRows
private theorem box17503_1_gram918_right_eq : splitChild? row17503Orientation.signs box17503_1_gram918_run8 0 0 1 8 (182548527105476) true = box17503_1_gram918_right := by decide +kernel

private def box17503_1_gram919_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram918_left.bind (run row17503Orientation.signs 8 0x90525042429882a542a5a28592858493a293a9439543438182a093a853a890a850a88493a293a94384a140a1a3814381a081508190318031))).map Grid.toRows)
private def box17503_1_gram919_run0 : Option (Grid 11) := box17503_1_gram919_run0Rows.map Grid.ofRows
private theorem box17503_1_gram919_run0_eq : (box17503_1_gram918_left.bind (run row17503Orientation.signs 8 0x90525042429882a542a5a28592858493a293a9439543438182a093a853a890a850a88493a293a94384a140a1a3814381a081508190318031)) = box17503_1_gram919_run0 := by decide +kernel

private def box17503_1_gram919_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram919_run0.bind (run row17503Orientation.signs 8 0x90525042429882a542a5a28592858493a293a9439543438182a093a853a890a850a88493a293a943))).map Grid.toRows)
private def box17503_1_gram919_run8 : Option (Grid 11) := box17503_1_gram919_run8Rows.map Grid.ofRows
private theorem box17503_1_gram919_run8_eq : (box17503_1_gram919_run0.bind (run row17503Orientation.signs 8 0x90525042429882a542a5a28592858493a293a9439543438182a093a853a890a850a88493a293a943)) = box17503_1_gram919_run8 := by decide +kernel

private def box17503_1_gram919_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram919_run8.bind (run row17503Orientation.signs 8 0x90525042429882a542a5a28592858493a293a94395434381))).map Grid.toRows)
private def box17503_1_gram919_run16 : Option (Grid 11) := box17503_1_gram919_run16Rows.map Grid.ofRows
private theorem box17503_1_gram919_run16_eq : (box17503_1_gram919_run8.bind (run row17503Orientation.signs 8 0x90525042429882a542a5a28592858493a293a94395434381)) = box17503_1_gram919_run16 := by decide +kernel

private def box17503_1_gram919_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram919_run16.bind (run row17503Orientation.signs 4 0x90525042429882a5))).map Grid.toRows)
private def box17503_1_gram919_run24 : Option (Grid 11) := box17503_1_gram919_run24Rows.map Grid.ofRows
private theorem box17503_1_gram919_run24_eq : (box17503_1_gram919_run16.bind (run row17503Orientation.signs 4 0x90525042429882a5)) = box17503_1_gram919_run24 := by decide +kernel

private theorem box17503_1_gram919_run : box17503_1_gram918_left.bind (run row17503Orientation.signs 28 0x90525042429882a542a5a28592858493a293a9439543438182a093a853a890a850a88493a293a94384a140a1a3814381a081508190318031) = box17503_1_gram919_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x90525042429882a542a5a28592858493a293a9439543438182a093a853a890a850a88493a293a94384a140a1a3814381a081508190318031 box17503_1_gram919_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x90525042429882a542a5a28592858493a293a9439543438182a093a853a890a850a88493a293a943 box17503_1_gram919_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x90525042429882a542a5a28592858493a293a94395434381 box17503_1_gram919_run16_eq (box17503_1_gram919_run24_eq)))

def box17503_1_gram919 : Tree 11 := .close 28 0x90525042429882a542a5a28592858493a293a9439543438182a093a853a890a850a88493a293a94384a140a1a3814381a081508190318031
private theorem box17503_1_gram919_checked : box17503_1_gram919.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram918_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram919_run (by decide +kernel)

private def box17503_1_gram920_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram918_right.bind (run row17503Orientation.signs 8 0x542042105098409821a551a48493a293a943905254a192a14381a2515031215095a893a851a891a48493a2939183a943954384a140a1a3814381a081508190318031))).map Grid.toRows)
private def box17503_1_gram920_run0 : Option (Grid 11) := box17503_1_gram920_run0Rows.map Grid.ofRows
private theorem box17503_1_gram920_run0_eq : (box17503_1_gram918_right.bind (run row17503Orientation.signs 8 0x542042105098409821a551a48493a293a943905254a192a14381a2515031215095a893a851a891a48493a2939183a943954384a140a1a3814381a081508190318031)) = box17503_1_gram920_run0 := by decide +kernel

private def box17503_1_gram920_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram920_run0.bind (run row17503Orientation.signs 8 0x542042105098409821a551a48493a293a943905254a192a14381a2515031215095a893a851a891a48493a2939183a9439543))).map Grid.toRows)
private def box17503_1_gram920_run8 : Option (Grid 11) := box17503_1_gram920_run8Rows.map Grid.ofRows
private theorem box17503_1_gram920_run8_eq : (box17503_1_gram920_run0.bind (run row17503Orientation.signs 8 0x542042105098409821a551a48493a293a943905254a192a14381a2515031215095a893a851a891a48493a2939183a9439543)) = box17503_1_gram920_run8 := by decide +kernel

private def box17503_1_gram920_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram920_run8.bind (run row17503Orientation.signs 8 0x542042105098409821a551a48493a293a943905254a192a14381a2515031215095a8))).map Grid.toRows)
private def box17503_1_gram920_run16 : Option (Grid 11) := box17503_1_gram920_run16Rows.map Grid.ofRows
private theorem box17503_1_gram920_run16_eq : (box17503_1_gram920_run8.bind (run row17503Orientation.signs 8 0x542042105098409821a551a48493a293a943905254a192a14381a2515031215095a8)) = box17503_1_gram920_run16 := by decide +kernel

private def box17503_1_gram920_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram920_run16.bind (run row17503Orientation.signs 8 0x542042105098409821a551a48493a293a943))).map Grid.toRows)
private def box17503_1_gram920_run24 : Option (Grid 11) := box17503_1_gram920_run24Rows.map Grid.ofRows
private theorem box17503_1_gram920_run24_eq : (box17503_1_gram920_run16.bind (run row17503Orientation.signs 8 0x542042105098409821a551a48493a293a943)) = box17503_1_gram920_run24 := by decide +kernel

private def box17503_1_gram920_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram920_run24.bind (run row17503Orientation.signs 1 0x5420))).map Grid.toRows)
private def box17503_1_gram920_run32 : Option (Grid 11) := box17503_1_gram920_run32Rows.map Grid.ofRows
private theorem box17503_1_gram920_run32_eq : (box17503_1_gram920_run24.bind (run row17503Orientation.signs 1 0x5420)) = box17503_1_gram920_run32 := by decide +kernel

private theorem box17503_1_gram920_run : box17503_1_gram918_right.bind (run row17503Orientation.signs 33 0x542042105098409821a551a48493a293a943905254a192a14381a2515031215095a893a851a891a48493a2939183a943954384a140a1a3814381a081508190318031) = box17503_1_gram920_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x542042105098409821a551a48493a293a943905254a192a14381a2515031215095a893a851a891a48493a2939183a943954384a140a1a3814381a081508190318031 box17503_1_gram920_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x542042105098409821a551a48493a293a943905254a192a14381a2515031215095a893a851a891a48493a2939183a9439543 box17503_1_gram920_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x542042105098409821a551a48493a293a943905254a192a14381a2515031215095a8 box17503_1_gram920_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x542042105098409821a551a48493a293a943 box17503_1_gram920_run24_eq (box17503_1_gram920_run32_eq))))

def box17503_1_gram920 : Tree 11 := .close 33 0x542042105098409821a551a48493a293a943905254a192a14381a2515031215095a893a851a891a48493a2939183a943954384a140a1a3814381a081508190318031
private theorem box17503_1_gram920_checked : box17503_1_gram920.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram918_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram920_run (by decide +kernel)

def box17503_1_gram918 : Tree 11 := .split 12 0x51a454a1a25193a851a454a1a94153a851a891a484a1a941 1 8 (182548527105476) box17503_1_gram919 box17503_1_gram920
private theorem box17503_1_gram918_checked : box17503_1_gram918.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram916_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram918_run box17503_1_gram918_left_eq box17503_1_gram918_right_eq box17503_1_gram919_checked box17503_1_gram920_checked

def box17503_1_gram916 : Tree 11 := .split 14 0x918393a851a454a14381a94151a884a591a451a4918354a1a371a941 8 10 (-26610279301584) box17503_1_gram917 box17503_1_gram918
private theorem box17503_1_gram916_checked : box17503_1_gram916.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram908_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram916_run box17503_1_gram916_left_eq box17503_1_gram916_right_eq box17503_1_gram917_checked box17503_1_gram918_checked

def box17503_1_gram908 : Tree 11 := .split 4 0x51a4938151a89183 1 10 (156200421425244) box17503_1_gram909 box17503_1_gram916
private theorem box17503_1_gram908_checked : box17503_1_gram908.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram896_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram908_run box17503_1_gram908_left_eq box17503_1_gram908_right_eq box17503_1_gram909_checked box17503_1_gram916_checked

def box17503_1_gram896 : Tree 11 := .split 0 0x0 1 8 (170019590148610) box17503_1_gram897 box17503_1_gram908
theorem box17503_1_gram896_checked : box17503_1_gram896.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram895_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram896_run box17503_1_gram896_left_eq box17503_1_gram896_right_eq box17503_1_gram897_checked box17503_1_gram908_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
