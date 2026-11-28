module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.Bounds

/-! # Gram checks for row 17503 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_3_gram1048_run : box17503_3_gram1047_left.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram1047_left :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram1047_left

private def box17503_3_gram1048_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1047_left 0 0 1 8 (171043600849265) false).map Grid.toRows)
private def box17503_3_gram1048_left : Option (Grid 11) := box17503_3_gram1048_leftRows.map Grid.ofRows
private theorem box17503_3_gram1048_left_eq : splitChild? row17503Orientation.signs box17503_3_gram1047_left 0 0 1 8 (171043600849265) false = box17503_3_gram1048_left := by decide +kernel

private def box17503_3_gram1048_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1047_left 0 0 1 8 (171043600849265) true).map Grid.toRows)
private def box17503_3_gram1048_right : Option (Grid 11) := box17503_3_gram1048_rightRows.map Grid.ofRows
private theorem box17503_3_gram1048_right_eq : splitChild? row17503Orientation.signs box17503_3_gram1047_left 0 0 1 8 (171043600849265) true = box17503_3_gram1048_right := by decide +kernel

private def box17503_3_gram1049_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1048_left.bind (run row17503Orientation.signs 8 0x84a591a454a1938151a4918354a151a451a88031))).map Grid.toRows)
private def box17503_3_gram1049_run0 : Option (Grid 11) := box17503_3_gram1049_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1049_run0_eq : (box17503_3_gram1048_left.bind (run row17503Orientation.signs 8 0x84a591a454a1938151a4918354a151a451a88031)) = box17503_3_gram1049_run0 := by decide +kernel

private def box17503_3_gram1049_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1049_run0.bind (run row17503Orientation.signs 2 0x84a591a4))).map Grid.toRows)
private def box17503_3_gram1049_run8 : Option (Grid 11) := box17503_3_gram1049_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1049_run8_eq : (box17503_3_gram1049_run0.bind (run row17503Orientation.signs 2 0x84a591a4)) = box17503_3_gram1049_run8 := by decide +kernel

private theorem box17503_3_gram1049_run : box17503_3_gram1048_left.bind (run row17503Orientation.signs 10 0x84a591a454a1938151a4918354a151a451a88031) = box17503_3_gram1049_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x84a591a454a1938151a4918354a151a451a88031 box17503_3_gram1049_run0_eq (box17503_3_gram1049_run8_eq)

private def box17503_3_gram1049_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1049_run8 0 0 1 10 (157345831954457) false).map Grid.toRows)
private def box17503_3_gram1049_left : Option (Grid 11) := box17503_3_gram1049_leftRows.map Grid.ofRows
private theorem box17503_3_gram1049_left_eq : splitChild? row17503Orientation.signs box17503_3_gram1049_run8 0 0 1 10 (157345831954457) false = box17503_3_gram1049_left := by decide +kernel

private def box17503_3_gram1049_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1049_run8 0 0 1 10 (157345831954457) true).map Grid.toRows)
private def box17503_3_gram1049_right : Option (Grid 11) := box17503_3_gram1049_rightRows.map Grid.ofRows
private theorem box17503_3_gram1049_right_eq : splitChild? row17503Orientation.signs box17503_3_gram1049_run8 0 0 1 10 (157345831954457) true = box17503_3_gram1049_right := by decide +kernel

private def box17503_3_gram1050_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1049_left.bind (run row17503Orientation.signs 6 0x9381918484a1a081a3719031))).map Grid.toRows)
private def box17503_3_gram1050_run0 : Option (Grid 11) := box17503_3_gram1050_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1050_run0_eq : (box17503_3_gram1049_left.bind (run row17503Orientation.signs 6 0x9381918484a1a081a3719031)) = box17503_3_gram1050_run0 := by decide +kernel

private theorem box17503_3_gram1050_run : box17503_3_gram1049_left.bind (run row17503Orientation.signs 6 0x9381918484a1a081a3719031) = box17503_3_gram1050_run0 :=
  box17503_3_gram1050_run0_eq

private def box17503_3_gram1050_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1050_run0 0 0 8 10 (-28707957821540) false).map Grid.toRows)
private def box17503_3_gram1050_left : Option (Grid 11) := box17503_3_gram1050_leftRows.map Grid.ofRows
private theorem box17503_3_gram1050_left_eq : splitChild? row17503Orientation.signs box17503_3_gram1050_run0 0 0 8 10 (-28707957821540) false = box17503_3_gram1050_left := by decide +kernel

private def box17503_3_gram1050_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1050_run0 0 0 8 10 (-28707957821540) true).map Grid.toRows)
private def box17503_3_gram1050_right : Option (Grid 11) := box17503_3_gram1050_rightRows.map Grid.ofRows
private theorem box17503_3_gram1050_right_eq : splitChild? row17503Orientation.signs box17503_3_gram1050_run0 0 0 8 10 (-28707957821540) true = box17503_3_gram1050_right := by decide +kernel

private def box17503_3_gram1051_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1050_left.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a94182a0a285918382a093a8a285a94182a0918354a1a25153a851a8a381))).map Grid.toRows)
private def box17503_3_gram1051_run0 : Option (Grid 11) := box17503_3_gram1051_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1051_run0_eq : (box17503_3_gram1050_left.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a94182a0a285918382a093a8a285a94182a0918354a1a25153a851a8a381)) = box17503_3_gram1051_run0 := by decide +kernel

private def box17503_3_gram1051_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1051_run0.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a94182a0a285918382a093a8a285))).map Grid.toRows)
private def box17503_3_gram1051_run8 : Option (Grid 11) := box17503_3_gram1051_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1051_run8_eq : (box17503_3_gram1051_run0.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a94182a0a285918382a093a8a285)) = box17503_3_gram1051_run8 := by decide +kernel

private def box17503_3_gram1051_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1051_run8.bind (run row17503Orientation.signs 3 0x93a8a9419183))).map Grid.toRows)
private def box17503_3_gram1051_run16 : Option (Grid 11) := box17503_3_gram1051_run16Rows.map Grid.ofRows
private theorem box17503_3_gram1051_run16_eq : (box17503_3_gram1051_run8.bind (run row17503Orientation.signs 3 0x93a8a9419183)) = box17503_3_gram1051_run16 := by decide +kernel

private theorem box17503_3_gram1051_run : box17503_3_gram1050_left.bind (run row17503Orientation.signs 19 0x93a8a941918393a8a94182a0a285918382a093a8a285a94182a0918354a1a25153a851a8a381) = box17503_3_gram1051_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x93a8a941918393a8a94182a0a285918382a093a8a285a94182a0918354a1a25153a851a8a381 box17503_3_gram1051_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x93a8a941918393a8a94182a0a285918382a093a8a285 box17503_3_gram1051_run8_eq (box17503_3_gram1051_run16_eq))

private def box17503_3_gram1051_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1051_run16 0 0 1 8 (158596804176731) false).map Grid.toRows)
private def box17503_3_gram1051_left : Option (Grid 11) := box17503_3_gram1051_leftRows.map Grid.ofRows
private theorem box17503_3_gram1051_left_eq : splitChild? row17503Orientation.signs box17503_3_gram1051_run16 0 0 1 8 (158596804176731) false = box17503_3_gram1051_left := by decide +kernel

private def box17503_3_gram1051_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1051_run16 0 0 1 8 (158596804176731) true).map Grid.toRows)
private def box17503_3_gram1051_right : Option (Grid 11) := box17503_3_gram1051_rightRows.map Grid.ofRows
private theorem box17503_3_gram1051_right_eq : splitChild? row17503Orientation.signs box17503_3_gram1051_run16 0 0 1 8 (158596804176731) true = box17503_3_gram1051_right := by decide +kernel

private def box17503_3_gram1052_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1051_left.bind (run row17503Orientation.signs 8 0x40989052408150a89285954384a14381a0818031))).map Grid.toRows)
private def box17503_3_gram1052_run0 : Option (Grid 11) := box17503_3_gram1052_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1052_run0_eq : (box17503_3_gram1051_left.bind (run row17503Orientation.signs 8 0x40989052408150a89285954384a14381a0818031)) = box17503_3_gram1052_run0 := by decide +kernel

private def box17503_3_gram1052_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1052_run0.bind (run row17503Orientation.signs 2 0x40989052))).map Grid.toRows)
private def box17503_3_gram1052_run8 : Option (Grid 11) := box17503_3_gram1052_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1052_run8_eq : (box17503_3_gram1052_run0.bind (run row17503Orientation.signs 2 0x40989052)) = box17503_3_gram1052_run8 := by decide +kernel

private theorem box17503_3_gram1052_run : box17503_3_gram1051_left.bind (run row17503Orientation.signs 10 0x40989052408150a89285954384a14381a0818031) = box17503_3_gram1052_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x40989052408150a89285954384a14381a0818031 box17503_3_gram1052_run0_eq (box17503_3_gram1052_run8_eq)

def box17503_3_gram1052 : Tree 11 := .close 10 0x40989052408150a89285954384a14381a0818031
private theorem box17503_3_gram1052_checked : box17503_3_gram1052.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1051_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram1052_run (by decide +kernel)

private def box17503_3_gram1053_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1051_right.bind (run row17503Orientation.signs 8 0x431040989052438150a89285954384a140a14381a0818031))).map Grid.toRows)
private def box17503_3_gram1053_run0 : Option (Grid 11) := box17503_3_gram1053_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1053_run0_eq : (box17503_3_gram1051_right.bind (run row17503Orientation.signs 8 0x431040989052438150a89285954384a140a14381a0818031)) = box17503_3_gram1053_run0 := by decide +kernel

private def box17503_3_gram1053_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1053_run0.bind (run row17503Orientation.signs 4 0x4310409890524381))).map Grid.toRows)
private def box17503_3_gram1053_run8 : Option (Grid 11) := box17503_3_gram1053_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1053_run8_eq : (box17503_3_gram1053_run0.bind (run row17503Orientation.signs 4 0x4310409890524381)) = box17503_3_gram1053_run8 := by decide +kernel

private theorem box17503_3_gram1053_run : box17503_3_gram1051_right.bind (run row17503Orientation.signs 12 0x431040989052438150a89285954384a140a14381a0818031) = box17503_3_gram1053_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x431040989052438150a89285954384a140a14381a0818031 box17503_3_gram1053_run0_eq (box17503_3_gram1053_run8_eq)

def box17503_3_gram1053 : Tree 11 := .close 12 0x431040989052438150a89285954384a140a14381a0818031
private theorem box17503_3_gram1053_checked : box17503_3_gram1053.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1051_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram1053_run (by decide +kernel)

def box17503_3_gram1051 : Tree 11 := .split 19 0x93a8a941918393a8a94182a0a285918382a093a8a285a94182a0918354a1a25153a851a8a381 1 8 (158596804176731) box17503_3_gram1052 box17503_3_gram1053
private theorem box17503_3_gram1051_checked : box17503_3_gram1051.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1050_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram1051_run box17503_3_gram1051_left_eq box17503_3_gram1051_right_eq box17503_3_gram1052_checked box17503_3_gram1053_checked

private def box17503_3_gram1054_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1050_right.bind (run row17503Orientation.signs 8 0x93a8a941a28582a0a285928582a0a2859183954382a093a854a14381a251a94153a851a8918484a1a381a081))).map Grid.toRows)
private def box17503_3_gram1054_run0 : Option (Grid 11) := box17503_3_gram1054_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1054_run0_eq : (box17503_3_gram1050_right.bind (run row17503Orientation.signs 8 0x93a8a941a28582a0a285928582a0a2859183954382a093a854a14381a251a94153a851a8918484a1a381a081)) = box17503_3_gram1054_run0 := by decide +kernel

private def box17503_3_gram1054_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1054_run0.bind (run row17503Orientation.signs 8 0x93a8a941a28582a0a285928582a0a2859183954382a093a854a14381))).map Grid.toRows)
private def box17503_3_gram1054_run8 : Option (Grid 11) := box17503_3_gram1054_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1054_run8_eq : (box17503_3_gram1054_run0.bind (run row17503Orientation.signs 8 0x93a8a941a28582a0a285928582a0a2859183954382a093a854a14381)) = box17503_3_gram1054_run8 := by decide +kernel

private def box17503_3_gram1054_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1054_run8.bind (run row17503Orientation.signs 6 0x93a8a941a28582a0a2859285))).map Grid.toRows)
private def box17503_3_gram1054_run16 : Option (Grid 11) := box17503_3_gram1054_run16Rows.map Grid.ofRows
private theorem box17503_3_gram1054_run16_eq : (box17503_3_gram1054_run8.bind (run row17503Orientation.signs 6 0x93a8a941a28582a0a2859285)) = box17503_3_gram1054_run16 := by decide +kernel

private theorem box17503_3_gram1054_run : box17503_3_gram1050_right.bind (run row17503Orientation.signs 22 0x93a8a941a28582a0a285928582a0a2859183954382a093a854a14381a251a94153a851a8918484a1a381a081) = box17503_3_gram1054_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x93a8a941a28582a0a285928582a0a2859183954382a093a854a14381a251a94153a851a8918484a1a381a081 box17503_3_gram1054_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x93a8a941a28582a0a285928582a0a2859183954382a093a854a14381 box17503_3_gram1054_run8_eq (box17503_3_gram1054_run16_eq))

private def box17503_3_gram1054_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1054_run16 0 0 1 8 (158596804176731) false).map Grid.toRows)
private def box17503_3_gram1054_left : Option (Grid 11) := box17503_3_gram1054_leftRows.map Grid.ofRows
private theorem box17503_3_gram1054_left_eq : splitChild? row17503Orientation.signs box17503_3_gram1054_run16 0 0 1 8 (158596804176731) false = box17503_3_gram1054_left := by decide +kernel

private def box17503_3_gram1054_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1054_run16 0 0 1 8 (158596804176731) true).map Grid.toRows)
private def box17503_3_gram1054_right : Option (Grid 11) := box17503_3_gram1054_rightRows.map Grid.ofRows
private theorem box17503_3_gram1054_right_eq : splitChild? row17503Orientation.signs box17503_3_gram1054_run16 0 0 1 8 (158596804176731) true = box17503_3_gram1054_right := by decide +kernel

private def box17503_3_gram1055_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1054_left.bind (run row17503Orientation.signs 8 0x905292a890a850a8a9439543a3814381a0818031))).map Grid.toRows)
private def box17503_3_gram1055_run0 : Option (Grid 11) := box17503_3_gram1055_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1055_run0_eq : (box17503_3_gram1054_left.bind (run row17503Orientation.signs 8 0x905292a890a850a8a9439543a3814381a0818031)) = box17503_3_gram1055_run0 := by decide +kernel

private def box17503_3_gram1055_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1055_run0.bind (run row17503Orientation.signs 2 0x905292a8))).map Grid.toRows)
private def box17503_3_gram1055_run8 : Option (Grid 11) := box17503_3_gram1055_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1055_run8_eq : (box17503_3_gram1055_run0.bind (run row17503Orientation.signs 2 0x905292a8)) = box17503_3_gram1055_run8 := by decide +kernel

private theorem box17503_3_gram1055_run : box17503_3_gram1054_left.bind (run row17503Orientation.signs 10 0x905292a890a850a8a9439543a3814381a0818031) = box17503_3_gram1055_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x905292a890a850a8a9439543a3814381a0818031 box17503_3_gram1055_run0_eq (box17503_3_gram1055_run8_eq)

def box17503_3_gram1055 : Tree 11 := .close 10 0x905292a890a850a8a9439543a3814381a0818031
private theorem box17503_3_gram1055_checked : box17503_3_gram1055.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1054_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram1055_run (by decide +kernel)

private def box17503_3_gram1056_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1054_right.bind (run row17503Orientation.signs 8 0x905292a890a850a8a9439543a3814381a0818031))).map Grid.toRows)
private def box17503_3_gram1056_run0 : Option (Grid 11) := box17503_3_gram1056_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1056_run0_eq : (box17503_3_gram1054_right.bind (run row17503Orientation.signs 8 0x905292a890a850a8a9439543a3814381a0818031)) = box17503_3_gram1056_run0 := by decide +kernel

private def box17503_3_gram1056_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1056_run0.bind (run row17503Orientation.signs 2 0x905292a8))).map Grid.toRows)
private def box17503_3_gram1056_run8 : Option (Grid 11) := box17503_3_gram1056_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1056_run8_eq : (box17503_3_gram1056_run0.bind (run row17503Orientation.signs 2 0x905292a8)) = box17503_3_gram1056_run8 := by decide +kernel

private theorem box17503_3_gram1056_run : box17503_3_gram1054_right.bind (run row17503Orientation.signs 10 0x905292a890a850a8a9439543a3814381a0818031) = box17503_3_gram1056_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x905292a890a850a8a9439543a3814381a0818031 box17503_3_gram1056_run0_eq (box17503_3_gram1056_run8_eq)

def box17503_3_gram1056 : Tree 11 := .close 10 0x905292a890a850a8a9439543a3814381a0818031
private theorem box17503_3_gram1056_checked : box17503_3_gram1056.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1054_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram1056_run (by decide +kernel)

def box17503_3_gram1054 : Tree 11 := .split 22 0x93a8a941a28582a0a285928582a0a2859183954382a093a854a14381a251a94153a851a8918484a1a381a081 1 8 (158596804176731) box17503_3_gram1055 box17503_3_gram1056
private theorem box17503_3_gram1054_checked : box17503_3_gram1054.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1050_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram1054_run box17503_3_gram1054_left_eq box17503_3_gram1054_right_eq box17503_3_gram1055_checked box17503_3_gram1056_checked

def box17503_3_gram1050 : Tree 11 := .split 6 0x9381918484a1a081a3719031 8 10 (-28707957821540) box17503_3_gram1051 box17503_3_gram1054
private theorem box17503_3_gram1050_checked : box17503_3_gram1050.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1049_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram1050_run box17503_3_gram1050_left_eq box17503_3_gram1050_right_eq box17503_3_gram1051_checked box17503_3_gram1054_checked

private def box17503_3_gram1057_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1049_right.bind (run row17503Orientation.signs 7 0x938191a484a1a371a941a0419031))).map Grid.toRows)
private def box17503_3_gram1057_run0 : Option (Grid 11) := box17503_3_gram1057_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1057_run0_eq : (box17503_3_gram1049_right.bind (run row17503Orientation.signs 7 0x938191a484a1a371a941a0419031)) = box17503_3_gram1057_run0 := by decide +kernel

private theorem box17503_3_gram1057_run : box17503_3_gram1049_right.bind (run row17503Orientation.signs 7 0x938191a484a1a371a941a0419031) = box17503_3_gram1057_run0 :=
  box17503_3_gram1057_run0_eq

private def box17503_3_gram1057_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1057_run0 0 0 8 10 (-28707957821540) false).map Grid.toRows)
private def box17503_3_gram1057_left : Option (Grid 11) := box17503_3_gram1057_leftRows.map Grid.ofRows
private theorem box17503_3_gram1057_left_eq : splitChild? row17503Orientation.signs box17503_3_gram1057_run0 0 0 8 10 (-28707957821540) false = box17503_3_gram1057_left := by decide +kernel

private def box17503_3_gram1057_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1057_run0 0 0 8 10 (-28707957821540) true).map Grid.toRows)
private def box17503_3_gram1057_right : Option (Grid 11) := box17503_3_gram1057_rightRows.map Grid.ofRows
private theorem box17503_3_gram1057_right_eq : splitChild? row17503Orientation.signs box17503_3_gram1057_run0 0 0 8 10 (-28707957821540) true = box17503_3_gram1057_right := by decide +kernel

private def box17503_3_gram1058_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1057_left.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a94191a4a251a94151a89183))).map Grid.toRows)
private def box17503_3_gram1058_run0 : Option (Grid 11) := box17503_3_gram1058_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1058_run0_eq : (box17503_3_gram1057_left.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a94191a4a251a94151a89183)) = box17503_3_gram1058_run0 := by decide +kernel

private def box17503_3_gram1058_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1058_run0.bind (run row17503Orientation.signs 2 0x93a8a941))).map Grid.toRows)
private def box17503_3_gram1058_run8 : Option (Grid 11) := box17503_3_gram1058_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1058_run8_eq : (box17503_3_gram1058_run0.bind (run row17503Orientation.signs 2 0x93a8a941)) = box17503_3_gram1058_run8 := by decide +kernel

private theorem box17503_3_gram1058_run : box17503_3_gram1057_left.bind (run row17503Orientation.signs 10 0x93a8a941918393a8a94191a4a251a94151a89183) = box17503_3_gram1058_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x93a8a941918393a8a94191a4a251a94151a89183 box17503_3_gram1058_run0_eq (box17503_3_gram1058_run8_eq)

private def box17503_3_gram1058_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1058_run8 0 0 1 8 (158596804176731) false).map Grid.toRows)
private def box17503_3_gram1058_left : Option (Grid 11) := box17503_3_gram1058_leftRows.map Grid.ofRows
private theorem box17503_3_gram1058_left_eq : splitChild? row17503Orientation.signs box17503_3_gram1058_run8 0 0 1 8 (158596804176731) false = box17503_3_gram1058_left := by decide +kernel

private def box17503_3_gram1058_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1058_run8 0 0 1 8 (158596804176731) true).map Grid.toRows)
private def box17503_3_gram1058_right : Option (Grid 11) := box17503_3_gram1058_rightRows.map Grid.ofRows
private theorem box17503_3_gram1058_right_eq : splitChild? row17503Orientation.signs box17503_3_gram1058_run8 0 0 1 8 (158596804176731) true = box17503_3_gram1058_right := by decide +kernel

private def box17503_3_gram1059_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1058_left.bind (run row17503Orientation.signs 8 0x809490529285954354a1438182a093a853a851a850a884a140a1a381a0818031))).map Grid.toRows)
private def box17503_3_gram1059_run0 : Option (Grid 11) := box17503_3_gram1059_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1059_run0_eq : (box17503_3_gram1058_left.bind (run row17503Orientation.signs 8 0x809490529285954354a1438182a093a853a851a850a884a140a1a381a0818031)) = box17503_3_gram1059_run0 := by decide +kernel

private def box17503_3_gram1059_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1059_run0.bind (run row17503Orientation.signs 8 0x809490529285954354a1438182a093a8))).map Grid.toRows)
private def box17503_3_gram1059_run8 : Option (Grid 11) := box17503_3_gram1059_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1059_run8_eq : (box17503_3_gram1059_run0.bind (run row17503Orientation.signs 8 0x809490529285954354a1438182a093a8)) = box17503_3_gram1059_run8 := by decide +kernel

private theorem box17503_3_gram1059_run : box17503_3_gram1058_left.bind (run row17503Orientation.signs 16 0x809490529285954354a1438182a093a853a851a850a884a140a1a381a0818031) = box17503_3_gram1059_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x809490529285954354a1438182a093a853a851a850a884a140a1a381a0818031 box17503_3_gram1059_run0_eq (box17503_3_gram1059_run8_eq)

def box17503_3_gram1059 : Tree 11 := .close 16 0x809490529285954354a1438182a093a853a851a850a884a140a1a381a0818031
private theorem box17503_3_gram1059_checked : box17503_3_gram1059.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1058_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram1059_run (by decide +kernel)

private def box17503_3_gram1060_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1058_right.bind (run row17503Orientation.signs 8 0x409880944093905295a893a890a89285a943954354a1438182a093a853a851a850a8a94384a150a140a1a3814381a0818031))).map Grid.toRows)
private def box17503_3_gram1060_run0 : Option (Grid 11) := box17503_3_gram1060_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1060_run0_eq : (box17503_3_gram1058_right.bind (run row17503Orientation.signs 8 0x409880944093905295a893a890a89285a943954354a1438182a093a853a851a850a8a94384a150a140a1a3814381a0818031)) = box17503_3_gram1060_run0 := by decide +kernel

private def box17503_3_gram1060_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1060_run0.bind (run row17503Orientation.signs 8 0x409880944093905295a893a890a89285a943954354a1438182a093a853a851a850a8))).map Grid.toRows)
private def box17503_3_gram1060_run8 : Option (Grid 11) := box17503_3_gram1060_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1060_run8_eq : (box17503_3_gram1060_run0.bind (run row17503Orientation.signs 8 0x409880944093905295a893a890a89285a943954354a1438182a093a853a851a850a8)) = box17503_3_gram1060_run8 := by decide +kernel

private def box17503_3_gram1060_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1060_run8.bind (run row17503Orientation.signs 8 0x409880944093905295a893a890a89285a943))).map Grid.toRows)
private def box17503_3_gram1060_run16 : Option (Grid 11) := box17503_3_gram1060_run16Rows.map Grid.ofRows
private theorem box17503_3_gram1060_run16_eq : (box17503_3_gram1060_run8.bind (run row17503Orientation.signs 8 0x409880944093905295a893a890a89285a943)) = box17503_3_gram1060_run16 := by decide +kernel

private def box17503_3_gram1060_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1060_run16.bind (run row17503Orientation.signs 1 0x4098))).map Grid.toRows)
private def box17503_3_gram1060_run24 : Option (Grid 11) := box17503_3_gram1060_run24Rows.map Grid.ofRows
private theorem box17503_3_gram1060_run24_eq : (box17503_3_gram1060_run16.bind (run row17503Orientation.signs 1 0x4098)) = box17503_3_gram1060_run24 := by decide +kernel

private theorem box17503_3_gram1060_run : box17503_3_gram1058_right.bind (run row17503Orientation.signs 25 0x409880944093905295a893a890a89285a943954354a1438182a093a853a851a850a8a94384a150a140a1a3814381a0818031) = box17503_3_gram1060_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x409880944093905295a893a890a89285a943954354a1438182a093a853a851a850a8a94384a150a140a1a3814381a0818031 box17503_3_gram1060_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x409880944093905295a893a890a89285a943954354a1438182a093a853a851a850a8 box17503_3_gram1060_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x409880944093905295a893a890a89285a943 box17503_3_gram1060_run16_eq (box17503_3_gram1060_run24_eq)))

def box17503_3_gram1060 : Tree 11 := .close 25 0x409880944093905295a893a890a89285a943954354a1438182a093a853a851a850a8a94384a150a140a1a3814381a0818031
private theorem box17503_3_gram1060_checked : box17503_3_gram1060.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1058_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram1060_run (by decide +kernel)

def box17503_3_gram1058 : Tree 11 := .split 10 0x93a8a941918393a8a94191a4a251a94151a89183 1 8 (158596804176731) box17503_3_gram1059 box17503_3_gram1060
private theorem box17503_3_gram1058_checked : box17503_3_gram1058.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1057_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram1058_run box17503_3_gram1058_left_eq box17503_3_gram1058_right_eq box17503_3_gram1059_checked box17503_3_gram1060_checked

private def box17503_3_gram1061_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1057_right.bind (run row17503Orientation.signs 8 0x93a8a285a94182a0a285918382a093a8a285a94182a0a285918382a054a150a1a25153a851a8918484a1a081))).map Grid.toRows)
private def box17503_3_gram1061_run0 : Option (Grid 11) := box17503_3_gram1061_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1061_run0_eq : (box17503_3_gram1057_right.bind (run row17503Orientation.signs 8 0x93a8a285a94182a0a285918382a093a8a285a94182a0a285918382a054a150a1a25153a851a8918484a1a081)) = box17503_3_gram1061_run0 := by decide +kernel

private def box17503_3_gram1061_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1061_run0.bind (run row17503Orientation.signs 8 0x93a8a285a94182a0a285918382a093a8a285a94182a0a285918382a0))).map Grid.toRows)
private def box17503_3_gram1061_run8 : Option (Grid 11) := box17503_3_gram1061_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1061_run8_eq : (box17503_3_gram1061_run0.bind (run row17503Orientation.signs 8 0x93a8a285a94182a0a285918382a093a8a285a94182a0a285918382a0)) = box17503_3_gram1061_run8 := by decide +kernel

private def box17503_3_gram1061_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1061_run8.bind (run row17503Orientation.signs 6 0x93a8a285a94182a0a2859183))).map Grid.toRows)
private def box17503_3_gram1061_run16 : Option (Grid 11) := box17503_3_gram1061_run16Rows.map Grid.ofRows
private theorem box17503_3_gram1061_run16_eq : (box17503_3_gram1061_run8.bind (run row17503Orientation.signs 6 0x93a8a285a94182a0a2859183)) = box17503_3_gram1061_run16 := by decide +kernel

private theorem box17503_3_gram1061_run : box17503_3_gram1057_right.bind (run row17503Orientation.signs 22 0x93a8a285a94182a0a285918382a093a8a285a94182a0a285918382a054a150a1a25153a851a8918484a1a081) = box17503_3_gram1061_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x93a8a285a94182a0a285918382a093a8a285a94182a0a285918382a054a150a1a25153a851a8918484a1a081 box17503_3_gram1061_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x93a8a285a94182a0a285918382a093a8a285a94182a0a285918382a0 box17503_3_gram1061_run8_eq (box17503_3_gram1061_run16_eq))

private def box17503_3_gram1061_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1061_run16 0 0 1 8 (158596804176731) false).map Grid.toRows)
private def box17503_3_gram1061_left : Option (Grid 11) := box17503_3_gram1061_leftRows.map Grid.ofRows
private theorem box17503_3_gram1061_left_eq : splitChild? row17503Orientation.signs box17503_3_gram1061_run16 0 0 1 8 (158596804176731) false = box17503_3_gram1061_left := by decide +kernel

private def box17503_3_gram1061_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1061_run16 0 0 1 8 (158596804176731) true).map Grid.toRows)
private def box17503_3_gram1061_right : Option (Grid 11) := box17503_3_gram1061_rightRows.map Grid.ofRows
private theorem box17503_3_gram1061_right_eq : splitChild? row17503Orientation.signs box17503_3_gram1061_run16 0 0 1 8 (158596804176731) true = box17503_3_gram1061_right := by decide +kernel

private def box17503_3_gram1062_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1061_left.bind (run row17503Orientation.signs 8 0x905292a890a850a89285a9439543a3814381a0818031))).map Grid.toRows)
private def box17503_3_gram1062_run0 : Option (Grid 11) := box17503_3_gram1062_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1062_run0_eq : (box17503_3_gram1061_left.bind (run row17503Orientation.signs 8 0x905292a890a850a89285a9439543a3814381a0818031)) = box17503_3_gram1062_run0 := by decide +kernel

private def box17503_3_gram1062_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1062_run0.bind (run row17503Orientation.signs 3 0x905292a890a8))).map Grid.toRows)
private def box17503_3_gram1062_run8 : Option (Grid 11) := box17503_3_gram1062_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1062_run8_eq : (box17503_3_gram1062_run0.bind (run row17503Orientation.signs 3 0x905292a890a8)) = box17503_3_gram1062_run8 := by decide +kernel

private theorem box17503_3_gram1062_run : box17503_3_gram1061_left.bind (run row17503Orientation.signs 11 0x905292a890a850a89285a9439543a3814381a0818031) = box17503_3_gram1062_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x905292a890a850a89285a9439543a3814381a0818031 box17503_3_gram1062_run0_eq (box17503_3_gram1062_run8_eq)

def box17503_3_gram1062 : Tree 11 := .close 11 0x905292a890a850a89285a9439543a3814381a0818031
private theorem box17503_3_gram1062_checked : box17503_3_gram1062.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1061_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram1062_run (by decide +kernel)

private def box17503_3_gram1063_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1061_right.bind (run row17503Orientation.signs 8 0x905292a890a850a89285a9439543a3814381a08150818031))).map Grid.toRows)
private def box17503_3_gram1063_run0 : Option (Grid 11) := box17503_3_gram1063_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1063_run0_eq : (box17503_3_gram1061_right.bind (run row17503Orientation.signs 8 0x905292a890a850a89285a9439543a3814381a08150818031)) = box17503_3_gram1063_run0 := by decide +kernel

private def box17503_3_gram1063_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1063_run0.bind (run row17503Orientation.signs 4 0x905292a890a850a8))).map Grid.toRows)
private def box17503_3_gram1063_run8 : Option (Grid 11) := box17503_3_gram1063_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1063_run8_eq : (box17503_3_gram1063_run0.bind (run row17503Orientation.signs 4 0x905292a890a850a8)) = box17503_3_gram1063_run8 := by decide +kernel

private theorem box17503_3_gram1063_run : box17503_3_gram1061_right.bind (run row17503Orientation.signs 12 0x905292a890a850a89285a9439543a3814381a08150818031) = box17503_3_gram1063_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x905292a890a850a89285a9439543a3814381a08150818031 box17503_3_gram1063_run0_eq (box17503_3_gram1063_run8_eq)

def box17503_3_gram1063 : Tree 11 := .close 12 0x905292a890a850a89285a9439543a3814381a08150818031
private theorem box17503_3_gram1063_checked : box17503_3_gram1063.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1061_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram1063_run (by decide +kernel)

def box17503_3_gram1061 : Tree 11 := .split 22 0x93a8a285a94182a0a285918382a093a8a285a94182a0a285918382a054a150a1a25153a851a8918484a1a081 1 8 (158596804176731) box17503_3_gram1062 box17503_3_gram1063
private theorem box17503_3_gram1061_checked : box17503_3_gram1061.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1057_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram1061_run box17503_3_gram1061_left_eq box17503_3_gram1061_right_eq box17503_3_gram1062_checked box17503_3_gram1063_checked

def box17503_3_gram1057 : Tree 11 := .split 7 0x938191a484a1a371a941a0419031 8 10 (-28707957821540) box17503_3_gram1058 box17503_3_gram1061
private theorem box17503_3_gram1057_checked : box17503_3_gram1057.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1049_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram1057_run box17503_3_gram1057_left_eq box17503_3_gram1057_right_eq box17503_3_gram1058_checked box17503_3_gram1061_checked

def box17503_3_gram1049 : Tree 11 := .split 10 0x84a591a454a1938151a4918354a151a451a88031 1 10 (157345831954457) box17503_3_gram1050 box17503_3_gram1057
private theorem box17503_3_gram1049_checked : box17503_3_gram1049.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1048_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram1049_run box17503_3_gram1049_left_eq box17503_3_gram1049_right_eq box17503_3_gram1050_checked box17503_3_gram1057_checked

private def box17503_3_gram1064_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1048_right.bind (run row17503Orientation.signs 5 0x938191a451a451a89183))).map Grid.toRows)
private def box17503_3_gram1064_run0 : Option (Grid 11) := box17503_3_gram1064_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1064_run0_eq : (box17503_3_gram1048_right.bind (run row17503Orientation.signs 5 0x938191a451a451a89183)) = box17503_3_gram1064_run0 := by decide +kernel

private theorem box17503_3_gram1064_run : box17503_3_gram1048_right.bind (run row17503Orientation.signs 5 0x938191a451a451a89183) = box17503_3_gram1064_run0 :=
  box17503_3_gram1064_run0_eq

private def box17503_3_gram1064_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1064_run0 0 0 1 10 (157345831954457) false).map Grid.toRows)
private def box17503_3_gram1064_left : Option (Grid 11) := box17503_3_gram1064_leftRows.map Grid.ofRows
private theorem box17503_3_gram1064_left_eq : splitChild? row17503Orientation.signs box17503_3_gram1064_run0 0 0 1 10 (157345831954457) false = box17503_3_gram1064_left := by decide +kernel

private def box17503_3_gram1064_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1064_run0 0 0 1 10 (157345831954457) true).map Grid.toRows)
private def box17503_3_gram1064_right : Option (Grid 11) := box17503_3_gram1064_rightRows.map Grid.ofRows
private theorem box17503_3_gram1064_right_eq : splitChild? row17503Orientation.signs box17503_3_gram1064_run0 0 0 1 10 (157345831954457) true = box17503_3_gram1064_right := by decide +kernel

private def box17503_3_gram1065_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1064_left.bind (run row17503Orientation.signs 4 0x84a184a554a1a371))).map Grid.toRows)
private def box17503_3_gram1065_run0 : Option (Grid 11) := box17503_3_gram1065_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1065_run0_eq : (box17503_3_gram1064_left.bind (run row17503Orientation.signs 4 0x84a184a554a1a371)) = box17503_3_gram1065_run0 := by decide +kernel

private theorem box17503_3_gram1065_run : box17503_3_gram1064_left.bind (run row17503Orientation.signs 4 0x84a184a554a1a371) = box17503_3_gram1065_run0 :=
  box17503_3_gram1065_run0_eq

private def box17503_3_gram1065_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1065_run0 0 0 8 10 (-28707957821540) false).map Grid.toRows)
private def box17503_3_gram1065_left : Option (Grid 11) := box17503_3_gram1065_leftRows.map Grid.ofRows
private theorem box17503_3_gram1065_left_eq : splitChild? row17503Orientation.signs box17503_3_gram1065_run0 0 0 8 10 (-28707957821540) false = box17503_3_gram1065_left := by decide +kernel

private def box17503_3_gram1065_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1065_run0 0 0 8 10 (-28707957821540) true).map Grid.toRows)
private def box17503_3_gram1065_right : Option (Grid 11) := box17503_3_gram1065_rightRows.map Grid.ofRows
private theorem box17503_3_gram1065_right_eq : splitChild? row17503Orientation.signs box17503_3_gram1065_run0 0 0 8 10 (-28707957821540) true = box17503_3_gram1065_right := by decide +kernel

private def box17503_3_gram1066_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1065_left.bind (run row17503Orientation.signs 8 0x93a8a251a94151a4918354a193a891a451a4a94153a851a891a49183a941))).map Grid.toRows)
private def box17503_3_gram1066_run0 : Option (Grid 11) := box17503_3_gram1066_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1066_run0_eq : (box17503_3_gram1065_left.bind (run row17503Orientation.signs 8 0x93a8a251a94151a4918354a193a891a451a4a94153a851a891a49183a941)) = box17503_3_gram1066_run0 := by decide +kernel

private def box17503_3_gram1066_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1066_run0.bind (run row17503Orientation.signs 7 0x93a8a251a94151a4918354a193a8))).map Grid.toRows)
private def box17503_3_gram1066_run8 : Option (Grid 11) := box17503_3_gram1066_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1066_run8_eq : (box17503_3_gram1066_run0.bind (run row17503Orientation.signs 7 0x93a8a251a94151a4918354a193a8)) = box17503_3_gram1066_run8 := by decide +kernel

private theorem box17503_3_gram1066_run : box17503_3_gram1065_left.bind (run row17503Orientation.signs 15 0x93a8a251a94151a4918354a193a891a451a4a94153a851a891a49183a941) = box17503_3_gram1066_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x93a8a251a94151a4918354a193a891a451a4a94153a851a891a49183a941 box17503_3_gram1066_run0_eq (box17503_3_gram1066_run8_eq)

private def box17503_3_gram1066_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1066_run8 0 0 1 8 (183490397521799) false).map Grid.toRows)
private def box17503_3_gram1066_left : Option (Grid 11) := box17503_3_gram1066_leftRows.map Grid.ofRows
private theorem box17503_3_gram1066_left_eq : splitChild? row17503Orientation.signs box17503_3_gram1066_run8 0 0 1 8 (183490397521799) false = box17503_3_gram1066_left := by decide +kernel

private def box17503_3_gram1066_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1066_run8 0 0 1 8 (183490397521799) true).map Grid.toRows)
private def box17503_3_gram1066_right : Option (Grid 11) := box17503_3_gram1066_rightRows.map Grid.ofRows
private theorem box17503_3_gram1066_right_eq : splitChild? row17503Orientation.signs box17503_3_gram1066_run8 0 0 1 8 (183490397521799) true = box17503_3_gram1066_right := by decide +kernel

private def box17503_3_gram1067_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1066_left.bind (run row17503Orientation.signs 8 0x841040989052928582a095a850a8a9439543504384a140a1a3814381a08190318031))).map Grid.toRows)
private def box17503_3_gram1067_run0 : Option (Grid 11) := box17503_3_gram1067_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1067_run0_eq : (box17503_3_gram1066_left.bind (run row17503Orientation.signs 8 0x841040989052928582a095a850a8a9439543504384a140a1a3814381a08190318031)) = box17503_3_gram1067_run0 := by decide +kernel

private def box17503_3_gram1067_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1067_run0.bind (run row17503Orientation.signs 8 0x841040989052928582a095a850a8a9439543))).map Grid.toRows)
private def box17503_3_gram1067_run8 : Option (Grid 11) := box17503_3_gram1067_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1067_run8_eq : (box17503_3_gram1067_run0.bind (run row17503Orientation.signs 8 0x841040989052928582a095a850a8a9439543)) = box17503_3_gram1067_run8 := by decide +kernel

private def box17503_3_gram1067_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1067_run8.bind (run row17503Orientation.signs 1 0x8410))).map Grid.toRows)
private def box17503_3_gram1067_run16 : Option (Grid 11) := box17503_3_gram1067_run16Rows.map Grid.ofRows
private theorem box17503_3_gram1067_run16_eq : (box17503_3_gram1067_run8.bind (run row17503Orientation.signs 1 0x8410)) = box17503_3_gram1067_run16 := by decide +kernel

private theorem box17503_3_gram1067_run : box17503_3_gram1066_left.bind (run row17503Orientation.signs 17 0x841040989052928582a095a850a8a9439543504384a140a1a3814381a08190318031) = box17503_3_gram1067_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x841040989052928582a095a850a8a9439543504384a140a1a3814381a08190318031 box17503_3_gram1067_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x841040989052928582a095a850a8a9439543 box17503_3_gram1067_run8_eq (box17503_3_gram1067_run16_eq))

def box17503_3_gram1067 : Tree 11 := .close 17 0x841040989052928582a095a850a8a9439543504384a140a1a3814381a08190318031
private theorem box17503_3_gram1067_checked : box17503_3_gram1067.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1066_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram1067_run (by decide +kernel)

private def box17503_3_gram1068_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1066_right.bind (run row17503Orientation.signs 8 0xa032a2913281a041a921a3213290a980a2809280218082409130213084104210321082a932a993a892a890a8a298409882a58295a94390524381a25142518490215095a893a892a85098409882a5829551a48493a943905254a192a14381a251a9419031215095a893a851a850a891a49183a943954384a140a1a3814381a08150818031))).map Grid.toRows)
private def box17503_3_gram1068_run0 : Option (Grid 11) := box17503_3_gram1068_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1068_run0_eq : (box17503_3_gram1066_right.bind (run row17503Orientation.signs 8 0xa032a2913281a041a921a3213290a980a2809280218082409130213084104210321082a932a993a892a890a8a298409882a58295a94390524381a25142518490215095a893a892a85098409882a5829551a48493a943905254a192a14381a251a9419031215095a893a851a850a891a49183a943954384a140a1a3814381a08150818031)) = box17503_3_gram1068_run0 := by decide +kernel

private def box17503_3_gram1068_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1068_run0.bind (run row17503Orientation.signs 8 0xa032a2913281a041a921a3213290a980a2809280218082409130213084104210321082a932a993a892a890a8a298409882a58295a94390524381a25142518490215095a893a892a85098409882a5829551a48493a943905254a192a14381a251a9419031215095a893a851a850a891a49183a943))).map Grid.toRows)
private def box17503_3_gram1068_run8 : Option (Grid 11) := box17503_3_gram1068_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1068_run8_eq : (box17503_3_gram1068_run0.bind (run row17503Orientation.signs 8 0xa032a2913281a041a921a3213290a980a2809280218082409130213084104210321082a932a993a892a890a8a298409882a58295a94390524381a25142518490215095a893a892a85098409882a5829551a48493a943905254a192a14381a251a9419031215095a893a851a850a891a49183a943)) = box17503_3_gram1068_run8 := by decide +kernel

private def box17503_3_gram1068_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1068_run8.bind (run row17503Orientation.signs 8 0xa032a2913281a041a921a3213290a980a2809280218082409130213084104210321082a932a993a892a890a8a298409882a58295a94390524381a25142518490215095a893a892a85098409882a5829551a48493a943905254a192a14381a251a9419031))).map Grid.toRows)
private def box17503_3_gram1068_run16 : Option (Grid 11) := box17503_3_gram1068_run16Rows.map Grid.ofRows
private theorem box17503_3_gram1068_run16_eq : (box17503_3_gram1068_run8.bind (run row17503Orientation.signs 8 0xa032a2913281a041a921a3213290a980a2809280218082409130213084104210321082a932a993a892a890a8a298409882a58295a94390524381a25142518490215095a893a892a85098409882a5829551a48493a943905254a192a14381a251a9419031)) = box17503_3_gram1068_run16 := by decide +kernel

private def box17503_3_gram1068_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1068_run16.bind (run row17503Orientation.signs 8 0xa032a2913281a041a921a3213290a980a2809280218082409130213084104210321082a932a993a892a890a8a298409882a58295a94390524381a25142518490215095a893a892a85098409882a5829551a48493))).map Grid.toRows)
private def box17503_3_gram1068_run24 : Option (Grid 11) := box17503_3_gram1068_run24Rows.map Grid.ofRows
private theorem box17503_3_gram1068_run24_eq : (box17503_3_gram1068_run16.bind (run row17503Orientation.signs 8 0xa032a2913281a041a921a3213290a980a2809280218082409130213084104210321082a932a993a892a890a8a298409882a58295a94390524381a25142518490215095a893a892a85098409882a5829551a48493)) = box17503_3_gram1068_run24 := by decide +kernel

private def box17503_3_gram1068_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1068_run24.bind (run row17503Orientation.signs 8 0xa032a2913281a041a921a3213290a980a2809280218082409130213084104210321082a932a993a892a890a8a298409882a58295a94390524381a25142518490215095a8))).map Grid.toRows)
private def box17503_3_gram1068_run32 : Option (Grid 11) := box17503_3_gram1068_run32Rows.map Grid.ofRows
private theorem box17503_3_gram1068_run32_eq : (box17503_3_gram1068_run24.bind (run row17503Orientation.signs 8 0xa032a2913281a041a921a3213290a980a2809280218082409130213084104210321082a932a993a892a890a8a298409882a58295a94390524381a25142518490215095a8)) = box17503_3_gram1068_run32 := by decide +kernel

private def box17503_3_gram1068_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1068_run32.bind (run row17503Orientation.signs 8 0xa032a2913281a041a921a3213290a980a2809280218082409130213084104210321082a932a993a892a890a8a298409882a58295))).map Grid.toRows)
private def box17503_3_gram1068_run40 : Option (Grid 11) := box17503_3_gram1068_run40Rows.map Grid.ofRows
private theorem box17503_3_gram1068_run40_eq : (box17503_3_gram1068_run32.bind (run row17503Orientation.signs 8 0xa032a2913281a041a921a3213290a980a2809280218082409130213084104210321082a932a993a892a890a8a298409882a58295)) = box17503_3_gram1068_run40 := by decide +kernel

private def box17503_3_gram1068_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1068_run40.bind (run row17503Orientation.signs 8 0xa032a2913281a041a921a3213290a980a2809280218082409130213084104210321082a9))).map Grid.toRows)
private def box17503_3_gram1068_run48 : Option (Grid 11) := box17503_3_gram1068_run48Rows.map Grid.ofRows
private theorem box17503_3_gram1068_run48_eq : (box17503_3_gram1068_run40.bind (run row17503Orientation.signs 8 0xa032a2913281a041a921a3213290a980a2809280218082409130213084104210321082a9)) = box17503_3_gram1068_run48 := by decide +kernel

private def box17503_3_gram1068_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1068_run48.bind (run row17503Orientation.signs 8 0xa032a2913281a041a921a3213290a980a2809280))).map Grid.toRows)
private def box17503_3_gram1068_run56 : Option (Grid 11) := box17503_3_gram1068_run56Rows.map Grid.ofRows
private theorem box17503_3_gram1068_run56_eq : (box17503_3_gram1068_run48.bind (run row17503Orientation.signs 8 0xa032a2913281a041a921a3213290a980a2809280)) = box17503_3_gram1068_run56 := by decide +kernel

private def box17503_3_gram1068_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1068_run56.bind (run row17503Orientation.signs 2 0xa032a291))).map Grid.toRows)
private def box17503_3_gram1068_run64 : Option (Grid 11) := box17503_3_gram1068_run64Rows.map Grid.ofRows
private theorem box17503_3_gram1068_run64_eq : (box17503_3_gram1068_run56.bind (run row17503Orientation.signs 2 0xa032a291)) = box17503_3_gram1068_run64 := by decide +kernel

private theorem box17503_3_gram1068_run : box17503_3_gram1066_right.bind (run row17503Orientation.signs 66 0xa032a2913281a041a921a3213290a980a2809280218082409130213084104210321082a932a993a892a890a8a298409882a58295a94390524381a25142518490215095a893a892a85098409882a5829551a48493a943905254a192a14381a251a9419031215095a893a851a850a891a49183a943954384a140a1a3814381a08150818031) = box17503_3_gram1068_run64 :=
  run_from_eq row17503Orientation.signs 8 58 0xa032a2913281a041a921a3213290a980a2809280218082409130213084104210321082a932a993a892a890a8a298409882a58295a94390524381a25142518490215095a893a892a85098409882a5829551a48493a943905254a192a14381a251a9419031215095a893a851a850a891a49183a943954384a140a1a3814381a08150818031 box17503_3_gram1068_run0_eq (run_from_eq row17503Orientation.signs 8 50 0xa032a2913281a041a921a3213290a980a2809280218082409130213084104210321082a932a993a892a890a8a298409882a58295a94390524381a25142518490215095a893a892a85098409882a5829551a48493a943905254a192a14381a251a9419031215095a893a851a850a891a49183a943 box17503_3_gram1068_run8_eq (run_from_eq row17503Orientation.signs 8 42 0xa032a2913281a041a921a3213290a980a2809280218082409130213084104210321082a932a993a892a890a8a298409882a58295a94390524381a25142518490215095a893a892a85098409882a5829551a48493a943905254a192a14381a251a9419031 box17503_3_gram1068_run16_eq (run_from_eq row17503Orientation.signs 8 34 0xa032a2913281a041a921a3213290a980a2809280218082409130213084104210321082a932a993a892a890a8a298409882a58295a94390524381a25142518490215095a893a892a85098409882a5829551a48493 box17503_3_gram1068_run24_eq (run_from_eq row17503Orientation.signs 8 26 0xa032a2913281a041a921a3213290a980a2809280218082409130213084104210321082a932a993a892a890a8a298409882a58295a94390524381a25142518490215095a8 box17503_3_gram1068_run32_eq (run_from_eq row17503Orientation.signs 8 18 0xa032a2913281a041a921a3213290a980a2809280218082409130213084104210321082a932a993a892a890a8a298409882a58295 box17503_3_gram1068_run40_eq (run_from_eq row17503Orientation.signs 8 10 0xa032a2913281a041a921a3213290a980a2809280218082409130213084104210321082a9 box17503_3_gram1068_run48_eq (run_from_eq row17503Orientation.signs 8 2 0xa032a2913281a041a921a3213290a980a2809280 box17503_3_gram1068_run56_eq (box17503_3_gram1068_run64_eq))))))))

def box17503_3_gram1068 : Tree 11 := .close 66 0xa032a2913281a041a921a3213290a980a2809280218082409130213084104210321082a932a993a892a890a8a298409882a58295a94390524381a25142518490215095a893a892a85098409882a5829551a48493a943905254a192a14381a251a9419031215095a893a851a850a891a49183a943954384a140a1a3814381a08150818031
private theorem box17503_3_gram1068_checked : box17503_3_gram1068.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1066_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram1068_run (by decide +kernel)

def box17503_3_gram1066 : Tree 11 := .split 15 0x93a8a251a94151a4918354a193a891a451a4a94153a851a891a49183a941 1 8 (183490397521799) box17503_3_gram1067 box17503_3_gram1068
private theorem box17503_3_gram1066_checked : box17503_3_gram1066.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1065_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram1066_run box17503_3_gram1066_left_eq box17503_3_gram1066_right_eq box17503_3_gram1067_checked box17503_3_gram1068_checked

private def box17503_3_gram1069_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1065_right.bind (run row17503Orientation.signs 8 0x93a8a251a94191a451a4918393a8a94151a89183))).map Grid.toRows)
private def box17503_3_gram1069_run0 : Option (Grid 11) := box17503_3_gram1069_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1069_run0_eq : (box17503_3_gram1065_right.bind (run row17503Orientation.signs 8 0x93a8a251a94191a451a4918393a8a94151a89183)) = box17503_3_gram1069_run0 := by decide +kernel

private def box17503_3_gram1069_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1069_run0.bind (run row17503Orientation.signs 2 0x93a8a251))).map Grid.toRows)
private def box17503_3_gram1069_run8 : Option (Grid 11) := box17503_3_gram1069_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1069_run8_eq : (box17503_3_gram1069_run0.bind (run row17503Orientation.signs 2 0x93a8a251)) = box17503_3_gram1069_run8 := by decide +kernel

private theorem box17503_3_gram1069_run : box17503_3_gram1065_right.bind (run row17503Orientation.signs 10 0x93a8a251a94191a451a4918393a8a94151a89183) = box17503_3_gram1069_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x93a8a251a94191a451a4918393a8a94151a89183 box17503_3_gram1069_run0_eq (box17503_3_gram1069_run8_eq)

private def box17503_3_gram1069_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1069_run8 0 0 1 8 (183490397521799) false).map Grid.toRows)
private def box17503_3_gram1069_left : Option (Grid 11) := box17503_3_gram1069_leftRows.map Grid.ofRows
private theorem box17503_3_gram1069_left_eq : splitChild? row17503Orientation.signs box17503_3_gram1069_run8 0 0 1 8 (183490397521799) false = box17503_3_gram1069_left := by decide +kernel

private def box17503_3_gram1069_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1069_run8 0 0 1 8 (183490397521799) true).map Grid.toRows)
private def box17503_3_gram1069_right : Option (Grid 11) := box17503_3_gram1069_rightRows.map Grid.ofRows
private theorem box17503_3_gram1069_right_eq : splitChild? row17503Orientation.signs box17503_3_gram1069_run8 0 0 1 8 (183490397521799) true = box17503_3_gram1069_right := by decide +kernel

private def box17503_3_gram1070_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1069_left.bind (run row17503Orientation.signs 8 0x84104098849390524381408193a892858493954354a1a94182a093a853a851a850a891849183a94384a1a3814381a081508190318031))).map Grid.toRows)
private def box17503_3_gram1070_run0 : Option (Grid 11) := box17503_3_gram1070_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1070_run0_eq : (box17503_3_gram1069_left.bind (run row17503Orientation.signs 8 0x84104098849390524381408193a892858493954354a1a94182a093a853a851a850a891849183a94384a1a3814381a081508190318031)) = box17503_3_gram1070_run0 := by decide +kernel

private def box17503_3_gram1070_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1070_run0.bind (run row17503Orientation.signs 8 0x84104098849390524381408193a892858493954354a1a94182a093a853a851a850a891849183))).map Grid.toRows)
private def box17503_3_gram1070_run8 : Option (Grid 11) := box17503_3_gram1070_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1070_run8_eq : (box17503_3_gram1070_run0.bind (run row17503Orientation.signs 8 0x84104098849390524381408193a892858493954354a1a94182a093a853a851a850a891849183)) = box17503_3_gram1070_run8 := by decide +kernel

private def box17503_3_gram1070_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1070_run8.bind (run row17503Orientation.signs 8 0x84104098849390524381408193a892858493954354a1))).map Grid.toRows)
private def box17503_3_gram1070_run16 : Option (Grid 11) := box17503_3_gram1070_run16Rows.map Grid.ofRows
private theorem box17503_3_gram1070_run16_eq : (box17503_3_gram1070_run8.bind (run row17503Orientation.signs 8 0x84104098849390524381408193a892858493954354a1)) = box17503_3_gram1070_run16 := by decide +kernel

private def box17503_3_gram1070_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1070_run16.bind (run row17503Orientation.signs 3 0x841040988493))).map Grid.toRows)
private def box17503_3_gram1070_run24 : Option (Grid 11) := box17503_3_gram1070_run24Rows.map Grid.ofRows
private theorem box17503_3_gram1070_run24_eq : (box17503_3_gram1070_run16.bind (run row17503Orientation.signs 3 0x841040988493)) = box17503_3_gram1070_run24 := by decide +kernel

private theorem box17503_3_gram1070_run : box17503_3_gram1069_left.bind (run row17503Orientation.signs 27 0x84104098849390524381408193a892858493954354a1a94182a093a853a851a850a891849183a94384a1a3814381a081508190318031) = box17503_3_gram1070_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x84104098849390524381408193a892858493954354a1a94182a093a853a851a850a891849183a94384a1a3814381a081508190318031 box17503_3_gram1070_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x84104098849390524381408193a892858493954354a1a94182a093a853a851a850a891849183 box17503_3_gram1070_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x84104098849390524381408193a892858493954354a1 box17503_3_gram1070_run16_eq (box17503_3_gram1070_run24_eq)))

def box17503_3_gram1070 : Tree 11 := .close 27 0x84104098849390524381408193a892858493954354a1a94182a093a853a851a850a891849183a94384a1a3814381a081508190318031
private theorem box17503_3_gram1070_checked : box17503_3_gram1070.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1069_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram1070_run (by decide +kernel)

private def box17503_3_gram1071_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1069_right.bind (run row17503Orientation.signs 8 0x84104098849390524381503195a8928551a48493954354a14381a94182a093a853a851a850a891a48493918384a140a1a3814381a081508190318031))).map Grid.toRows)
private def box17503_3_gram1071_run0 : Option (Grid 11) := box17503_3_gram1071_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1071_run0_eq : (box17503_3_gram1069_right.bind (run row17503Orientation.signs 8 0x84104098849390524381503195a8928551a48493954354a14381a94182a093a853a851a850a891a48493918384a140a1a3814381a081508190318031)) = box17503_3_gram1071_run0 := by decide +kernel

private def box17503_3_gram1071_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1071_run0.bind (run row17503Orientation.signs 8 0x84104098849390524381503195a8928551a48493954354a14381a94182a093a853a851a850a891a484939183))).map Grid.toRows)
private def box17503_3_gram1071_run8 : Option (Grid 11) := box17503_3_gram1071_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1071_run8_eq : (box17503_3_gram1071_run0.bind (run row17503Orientation.signs 8 0x84104098849390524381503195a8928551a48493954354a14381a94182a093a853a851a850a891a484939183)) = box17503_3_gram1071_run8 := by decide +kernel

private def box17503_3_gram1071_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1071_run8.bind (run row17503Orientation.signs 8 0x84104098849390524381503195a8928551a48493954354a14381a941))).map Grid.toRows)
private def box17503_3_gram1071_run16 : Option (Grid 11) := box17503_3_gram1071_run16Rows.map Grid.ofRows
private theorem box17503_3_gram1071_run16_eq : (box17503_3_gram1071_run8.bind (run row17503Orientation.signs 8 0x84104098849390524381503195a8928551a48493954354a14381a941)) = box17503_3_gram1071_run16 := by decide +kernel

private def box17503_3_gram1071_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1071_run16.bind (run row17503Orientation.signs 6 0x841040988493905243815031))).map Grid.toRows)
private def box17503_3_gram1071_run24 : Option (Grid 11) := box17503_3_gram1071_run24Rows.map Grid.ofRows
private theorem box17503_3_gram1071_run24_eq : (box17503_3_gram1071_run16.bind (run row17503Orientation.signs 6 0x841040988493905243815031)) = box17503_3_gram1071_run24 := by decide +kernel

private theorem box17503_3_gram1071_run : box17503_3_gram1069_right.bind (run row17503Orientation.signs 30 0x84104098849390524381503195a8928551a48493954354a14381a94182a093a853a851a850a891a48493918384a140a1a3814381a081508190318031) = box17503_3_gram1071_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x84104098849390524381503195a8928551a48493954354a14381a94182a093a853a851a850a891a48493918384a140a1a3814381a081508190318031 box17503_3_gram1071_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x84104098849390524381503195a8928551a48493954354a14381a94182a093a853a851a850a891a484939183 box17503_3_gram1071_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x84104098849390524381503195a8928551a48493954354a14381a941 box17503_3_gram1071_run16_eq (box17503_3_gram1071_run24_eq)))

def box17503_3_gram1071 : Tree 11 := .close 30 0x84104098849390524381503195a8928551a48493954354a14381a94182a093a853a851a850a891a48493918384a140a1a3814381a081508190318031
private theorem box17503_3_gram1071_checked : box17503_3_gram1071.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1069_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram1071_run (by decide +kernel)

def box17503_3_gram1069 : Tree 11 := .split 10 0x93a8a251a94191a451a4918393a8a94151a89183 1 8 (183490397521799) box17503_3_gram1070 box17503_3_gram1071
private theorem box17503_3_gram1069_checked : box17503_3_gram1069.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1065_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram1069_run box17503_3_gram1069_left_eq box17503_3_gram1069_right_eq box17503_3_gram1070_checked box17503_3_gram1071_checked

def box17503_3_gram1065 : Tree 11 := .split 4 0x84a184a554a1a371 8 10 (-28707957821540) box17503_3_gram1066 box17503_3_gram1069
private theorem box17503_3_gram1065_checked : box17503_3_gram1065.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1064_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram1065_run box17503_3_gram1065_left_eq box17503_3_gram1065_right_eq box17503_3_gram1066_checked box17503_3_gram1069_checked

private def box17503_3_gram1072_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1064_right.bind (run row17503Orientation.signs 8 0x93a891a49183a94193a891a49183a94193a891a49183a94193a891a49183a94193a891a49183a94193a891a451a4918354a1a94193a891a451a4918354a14381a94193a884a591a451a454a1a94151a851a49183a371))).map Grid.toRows)
private def box17503_3_gram1072_run0 : Option (Grid 11) := box17503_3_gram1072_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1072_run0_eq : (box17503_3_gram1064_right.bind (run row17503Orientation.signs 8 0x93a891a49183a94193a891a49183a94193a891a49183a94193a891a49183a94193a891a49183a94193a891a451a4918354a1a94193a891a451a4918354a14381a94193a884a591a451a454a1a94151a851a49183a371)) = box17503_3_gram1072_run0 := by decide +kernel

private def box17503_3_gram1072_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1072_run0.bind (run row17503Orientation.signs 8 0x93a891a49183a94193a891a49183a94193a891a49183a94193a891a49183a94193a891a49183a94193a891a451a4918354a1a94193a891a451a4918354a14381a94193a884a5))).map Grid.toRows)
private def box17503_3_gram1072_run8 : Option (Grid 11) := box17503_3_gram1072_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1072_run8_eq : (box17503_3_gram1072_run0.bind (run row17503Orientation.signs 8 0x93a891a49183a94193a891a49183a94193a891a49183a94193a891a49183a94193a891a49183a94193a891a451a4918354a1a94193a891a451a4918354a14381a94193a884a5)) = box17503_3_gram1072_run8 := by decide +kernel

private def box17503_3_gram1072_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1072_run8.bind (run row17503Orientation.signs 8 0x93a891a49183a94193a891a49183a94193a891a49183a94193a891a49183a94193a891a49183a94193a891a451a4918354a1a94193a8))).map Grid.toRows)
private def box17503_3_gram1072_run16 : Option (Grid 11) := box17503_3_gram1072_run16Rows.map Grid.ofRows
private theorem box17503_3_gram1072_run16_eq : (box17503_3_gram1072_run8.bind (run row17503Orientation.signs 8 0x93a891a49183a94193a891a49183a94193a891a49183a94193a891a49183a94193a891a49183a94193a891a451a4918354a1a94193a8)) = box17503_3_gram1072_run16 := by decide +kernel

private def box17503_3_gram1072_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1072_run16.bind (run row17503Orientation.signs 8 0x93a891a49183a94193a891a49183a94193a891a49183a94193a891a49183a94193a891a49183))).map Grid.toRows)
private def box17503_3_gram1072_run24 : Option (Grid 11) := box17503_3_gram1072_run24Rows.map Grid.ofRows
private theorem box17503_3_gram1072_run24_eq : (box17503_3_gram1072_run16.bind (run row17503Orientation.signs 8 0x93a891a49183a94193a891a49183a94193a891a49183a94193a891a49183a94193a891a49183)) = box17503_3_gram1072_run24 := by decide +kernel

private def box17503_3_gram1072_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1072_run24.bind (run row17503Orientation.signs 8 0x93a891a49183a94193a891a49183a94193a891a49183))).map Grid.toRows)
private def box17503_3_gram1072_run32 : Option (Grid 11) := box17503_3_gram1072_run32Rows.map Grid.ofRows
private theorem box17503_3_gram1072_run32_eq : (box17503_3_gram1072_run24.bind (run row17503Orientation.signs 8 0x93a891a49183a94193a891a49183a94193a891a49183)) = box17503_3_gram1072_run32 := by decide +kernel

private def box17503_3_gram1072_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1072_run32.bind (run row17503Orientation.signs 3 0x93a891a49183))).map Grid.toRows)
private def box17503_3_gram1072_run40 : Option (Grid 11) := box17503_3_gram1072_run40Rows.map Grid.ofRows
private theorem box17503_3_gram1072_run40_eq : (box17503_3_gram1072_run32.bind (run row17503Orientation.signs 3 0x93a891a49183)) = box17503_3_gram1072_run40 := by decide +kernel

private theorem box17503_3_gram1072_run : box17503_3_gram1064_right.bind (run row17503Orientation.signs 43 0x93a891a49183a94193a891a49183a94193a891a49183a94193a891a49183a94193a891a49183a94193a891a451a4918354a1a94193a891a451a4918354a14381a94193a884a591a451a454a1a94151a851a49183a371) = box17503_3_gram1072_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x93a891a49183a94193a891a49183a94193a891a49183a94193a891a49183a94193a891a49183a94193a891a451a4918354a1a94193a891a451a4918354a14381a94193a884a591a451a454a1a94151a851a49183a371 box17503_3_gram1072_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x93a891a49183a94193a891a49183a94193a891a49183a94193a891a49183a94193a891a49183a94193a891a451a4918354a1a94193a891a451a4918354a14381a94193a884a5 box17503_3_gram1072_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x93a891a49183a94193a891a49183a94193a891a49183a94193a891a49183a94193a891a49183a94193a891a451a4918354a1a94193a8 box17503_3_gram1072_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x93a891a49183a94193a891a49183a94193a891a49183a94193a891a49183a94193a891a49183 box17503_3_gram1072_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x93a891a49183a94193a891a49183a94193a891a49183 box17503_3_gram1072_run32_eq (box17503_3_gram1072_run40_eq)))))

private def box17503_3_gram1072_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1072_run40 0 0 8 10 (-28707957821540) false).map Grid.toRows)
private def box17503_3_gram1072_left : Option (Grid 11) := box17503_3_gram1072_leftRows.map Grid.ofRows
private theorem box17503_3_gram1072_left_eq : splitChild? row17503Orientation.signs box17503_3_gram1072_run40 0 0 8 10 (-28707957821540) false = box17503_3_gram1072_left := by decide +kernel

private def box17503_3_gram1072_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1072_run40 0 0 8 10 (-28707957821540) true).map Grid.toRows)
private def box17503_3_gram1072_right : Option (Grid 11) := box17503_3_gram1072_rightRows.map Grid.ofRows
private theorem box17503_3_gram1072_right_eq : splitChild? row17503Orientation.signs box17503_3_gram1072_run40 0 0 8 10 (-28707957821540) true = box17503_3_gram1072_right := by decide +kernel

private def box17503_3_gram1073_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1072_left.bind (run row17503Orientation.signs 8 0xa932a9413290a2809130a310321093a8a09882959052a251a941903121509130a31095a893a892a8a098509882a5829591a49052a251a94190312150913095a893a85098928591a49052a9419031913095a893a85098928591a49052a941903195a893a8509882a5928591a491839052a251a94195a893a8509882a5928591a451a49183905254a15081a251a941903195a893a882a5928591a451a4918354a1a251a94195a893a882a591a451a49183954354a1a251a94193a853a851a891a49183a941))).map Grid.toRows)
private def box17503_3_gram1073_run0 : Option (Grid 11) := box17503_3_gram1073_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1073_run0_eq : (box17503_3_gram1072_left.bind (run row17503Orientation.signs 8 0xa932a9413290a2809130a310321093a8a09882959052a251a941903121509130a31095a893a892a8a098509882a5829591a49052a251a94190312150913095a893a85098928591a49052a9419031913095a893a85098928591a49052a941903195a893a8509882a5928591a491839052a251a94195a893a8509882a5928591a451a49183905254a15081a251a941903195a893a882a5928591a451a4918354a1a251a94195a893a882a591a451a49183954354a1a251a94193a853a851a891a49183a941)) = box17503_3_gram1073_run0 := by decide +kernel

private def box17503_3_gram1073_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1073_run0.bind (run row17503Orientation.signs 8 0xa932a9413290a2809130a310321093a8a09882959052a251a941903121509130a31095a893a892a8a098509882a5829591a49052a251a94190312150913095a893a85098928591a49052a9419031913095a893a85098928591a49052a941903195a893a8509882a5928591a491839052a251a94195a893a8509882a5928591a451a49183905254a15081a251a941903195a893a882a5928591a451a4918354a1a251a94195a893a882a591a451a49183954354a1))).map Grid.toRows)
private def box17503_3_gram1073_run8 : Option (Grid 11) := box17503_3_gram1073_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1073_run8_eq : (box17503_3_gram1073_run0.bind (run row17503Orientation.signs 8 0xa932a9413290a2809130a310321093a8a09882959052a251a941903121509130a31095a893a892a8a098509882a5829591a49052a251a94190312150913095a893a85098928591a49052a9419031913095a893a85098928591a49052a941903195a893a8509882a5928591a491839052a251a94195a893a8509882a5928591a451a49183905254a15081a251a941903195a893a882a5928591a451a4918354a1a251a94195a893a882a591a451a49183954354a1)) = box17503_3_gram1073_run8 := by decide +kernel

private def box17503_3_gram1073_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1073_run8.bind (run row17503Orientation.signs 8 0xa932a9413290a2809130a310321093a8a09882959052a251a941903121509130a31095a893a892a8a098509882a5829591a49052a251a94190312150913095a893a85098928591a49052a9419031913095a893a85098928591a49052a941903195a893a8509882a5928591a491839052a251a94195a893a8509882a5928591a451a49183905254a15081a251a941903195a893a882a5928591a451a4918354a1a251a941))).map Grid.toRows)
private def box17503_3_gram1073_run16 : Option (Grid 11) := box17503_3_gram1073_run16Rows.map Grid.ofRows
private theorem box17503_3_gram1073_run16_eq : (box17503_3_gram1073_run8.bind (run row17503Orientation.signs 8 0xa932a9413290a2809130a310321093a8a09882959052a251a941903121509130a31095a893a892a8a098509882a5829591a49052a251a94190312150913095a893a85098928591a49052a9419031913095a893a85098928591a49052a941903195a893a8509882a5928591a491839052a251a94195a893a8509882a5928591a451a49183905254a15081a251a941903195a893a882a5928591a451a4918354a1a251a941)) = box17503_3_gram1073_run16 := by decide +kernel

private def box17503_3_gram1073_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1073_run16.bind (run row17503Orientation.signs 8 0xa932a9413290a2809130a310321093a8a09882959052a251a941903121509130a31095a893a892a8a098509882a5829591a49052a251a94190312150913095a893a85098928591a49052a9419031913095a893a85098928591a49052a941903195a893a8509882a5928591a491839052a251a94195a893a8509882a5928591a451a49183905254a15081a251a941903195a893a8))).map Grid.toRows)
private def box17503_3_gram1073_run24 : Option (Grid 11) := box17503_3_gram1073_run24Rows.map Grid.ofRows
private theorem box17503_3_gram1073_run24_eq : (box17503_3_gram1073_run16.bind (run row17503Orientation.signs 8 0xa932a9413290a2809130a310321093a8a09882959052a251a941903121509130a31095a893a892a8a098509882a5829591a49052a251a94190312150913095a893a85098928591a49052a9419031913095a893a85098928591a49052a941903195a893a8509882a5928591a491839052a251a94195a893a8509882a5928591a451a49183905254a15081a251a941903195a893a8)) = box17503_3_gram1073_run24 := by decide +kernel

private def box17503_3_gram1073_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1073_run24.bind (run row17503Orientation.signs 8 0xa932a9413290a2809130a310321093a8a09882959052a251a941903121509130a31095a893a892a8a098509882a5829591a49052a251a94190312150913095a893a85098928591a49052a9419031913095a893a85098928591a49052a941903195a893a8509882a5928591a491839052a251a94195a893a8509882a5928591a451a49183))).map Grid.toRows)
private def box17503_3_gram1073_run32 : Option (Grid 11) := box17503_3_gram1073_run32Rows.map Grid.ofRows
private theorem box17503_3_gram1073_run32_eq : (box17503_3_gram1073_run24.bind (run row17503Orientation.signs 8 0xa932a9413290a2809130a310321093a8a09882959052a251a941903121509130a31095a893a892a8a098509882a5829591a49052a251a94190312150913095a893a85098928591a49052a9419031913095a893a85098928591a49052a941903195a893a8509882a5928591a491839052a251a94195a893a8509882a5928591a451a49183)) = box17503_3_gram1073_run32 := by decide +kernel

private def box17503_3_gram1073_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1073_run32.bind (run row17503Orientation.signs 8 0xa932a9413290a2809130a310321093a8a09882959052a251a941903121509130a31095a893a892a8a098509882a5829591a49052a251a94190312150913095a893a85098928591a49052a9419031913095a893a85098928591a49052a941903195a893a8509882a5928591a491839052a251a941))).map Grid.toRows)
private def box17503_3_gram1073_run40 : Option (Grid 11) := box17503_3_gram1073_run40Rows.map Grid.ofRows
private theorem box17503_3_gram1073_run40_eq : (box17503_3_gram1073_run32.bind (run row17503Orientation.signs 8 0xa932a9413290a2809130a310321093a8a09882959052a251a941903121509130a31095a893a892a8a098509882a5829591a49052a251a94190312150913095a893a85098928591a49052a9419031913095a893a85098928591a49052a941903195a893a8509882a5928591a491839052a251a941)) = box17503_3_gram1073_run40 := by decide +kernel

private def box17503_3_gram1073_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1073_run40.bind (run row17503Orientation.signs 8 0xa932a9413290a2809130a310321093a8a09882959052a251a941903121509130a31095a893a892a8a098509882a5829591a49052a251a94190312150913095a893a85098928591a49052a9419031913095a893a85098928591a49052a941903195a893a8))).map Grid.toRows)
private def box17503_3_gram1073_run48 : Option (Grid 11) := box17503_3_gram1073_run48Rows.map Grid.ofRows
private theorem box17503_3_gram1073_run48_eq : (box17503_3_gram1073_run40.bind (run row17503Orientation.signs 8 0xa932a9413290a2809130a310321093a8a09882959052a251a941903121509130a31095a893a892a8a098509882a5829591a49052a251a94190312150913095a893a85098928591a49052a9419031913095a893a85098928591a49052a941903195a893a8)) = box17503_3_gram1073_run48 := by decide +kernel

private def box17503_3_gram1073_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1073_run48.bind (run row17503Orientation.signs 8 0xa932a9413290a2809130a310321093a8a09882959052a251a941903121509130a31095a893a892a8a098509882a5829591a49052a251a94190312150913095a893a85098928591a49052a9419031913095a893a8))).map Grid.toRows)
private def box17503_3_gram1073_run56 : Option (Grid 11) := box17503_3_gram1073_run56Rows.map Grid.ofRows
private theorem box17503_3_gram1073_run56_eq : (box17503_3_gram1073_run48.bind (run row17503Orientation.signs 8 0xa932a9413290a2809130a310321093a8a09882959052a251a941903121509130a31095a893a892a8a098509882a5829591a49052a251a94190312150913095a893a85098928591a49052a9419031913095a893a8)) = box17503_3_gram1073_run56 := by decide +kernel

private def box17503_3_gram1073_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1073_run56.bind (run row17503Orientation.signs 8 0xa932a9413290a2809130a310321093a8a09882959052a251a941903121509130a31095a893a892a8a098509882a5829591a49052a251a94190312150913095a893a85098))).map Grid.toRows)
private def box17503_3_gram1073_run64 : Option (Grid 11) := box17503_3_gram1073_run64Rows.map Grid.ofRows
private theorem box17503_3_gram1073_run64_eq : (box17503_3_gram1073_run56.bind (run row17503Orientation.signs 8 0xa932a9413290a2809130a310321093a8a09882959052a251a941903121509130a31095a893a892a8a098509882a5829591a49052a251a94190312150913095a893a85098)) = box17503_3_gram1073_run64 := by decide +kernel

private def box17503_3_gram1073_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1073_run64.bind (run row17503Orientation.signs 8 0xa932a9413290a2809130a310321093a8a09882959052a251a941903121509130a31095a893a892a8a098509882a5829591a49052))).map Grid.toRows)
private def box17503_3_gram1073_run72 : Option (Grid 11) := box17503_3_gram1073_run72Rows.map Grid.ofRows
private theorem box17503_3_gram1073_run72_eq : (box17503_3_gram1073_run64.bind (run row17503Orientation.signs 8 0xa932a9413290a2809130a310321093a8a09882959052a251a941903121509130a31095a893a892a8a098509882a5829591a49052)) = box17503_3_gram1073_run72 := by decide +kernel

private def box17503_3_gram1073_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1073_run72.bind (run row17503Orientation.signs 8 0xa932a9413290a2809130a310321093a8a09882959052a251a941903121509130a31095a8))).map Grid.toRows)
private def box17503_3_gram1073_run80 : Option (Grid 11) := box17503_3_gram1073_run80Rows.map Grid.ofRows
private theorem box17503_3_gram1073_run80_eq : (box17503_3_gram1073_run72.bind (run row17503Orientation.signs 8 0xa932a9413290a2809130a310321093a8a09882959052a251a941903121509130a31095a8)) = box17503_3_gram1073_run80 := by decide +kernel

private def box17503_3_gram1073_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1073_run80.bind (run row17503Orientation.signs 8 0xa932a9413290a2809130a310321093a8a0988295))).map Grid.toRows)
private def box17503_3_gram1073_run88 : Option (Grid 11) := box17503_3_gram1073_run88Rows.map Grid.ofRows
private theorem box17503_3_gram1073_run88_eq : (box17503_3_gram1073_run80.bind (run row17503Orientation.signs 8 0xa932a9413290a2809130a310321093a8a0988295)) = box17503_3_gram1073_run88 := by decide +kernel

private def box17503_3_gram1073_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1073_run88.bind (run row17503Orientation.signs 2 0xa932a941))).map Grid.toRows)
private def box17503_3_gram1073_run96 : Option (Grid 11) := box17503_3_gram1073_run96Rows.map Grid.ofRows
private theorem box17503_3_gram1073_run96_eq : (box17503_3_gram1073_run88.bind (run row17503Orientation.signs 2 0xa932a941)) = box17503_3_gram1073_run96 := by decide +kernel

private theorem box17503_3_gram1073_run : box17503_3_gram1072_left.bind (run row17503Orientation.signs 98 0xa932a9413290a2809130a310321093a8a09882959052a251a941903121509130a31095a893a892a8a098509882a5829591a49052a251a94190312150913095a893a85098928591a49052a9419031913095a893a85098928591a49052a941903195a893a8509882a5928591a491839052a251a94195a893a8509882a5928591a451a49183905254a15081a251a941903195a893a882a5928591a451a4918354a1a251a94195a893a882a591a451a49183954354a1a251a94193a853a851a891a49183a941) = box17503_3_gram1073_run96 :=
  run_from_eq row17503Orientation.signs 8 90 0xa932a9413290a2809130a310321093a8a09882959052a251a941903121509130a31095a893a892a8a098509882a5829591a49052a251a94190312150913095a893a85098928591a49052a9419031913095a893a85098928591a49052a941903195a893a8509882a5928591a491839052a251a94195a893a8509882a5928591a451a49183905254a15081a251a941903195a893a882a5928591a451a4918354a1a251a94195a893a882a591a451a49183954354a1a251a94193a853a851a891a49183a941 box17503_3_gram1073_run0_eq (run_from_eq row17503Orientation.signs 8 82 0xa932a9413290a2809130a310321093a8a09882959052a251a941903121509130a31095a893a892a8a098509882a5829591a49052a251a94190312150913095a893a85098928591a49052a9419031913095a893a85098928591a49052a941903195a893a8509882a5928591a491839052a251a94195a893a8509882a5928591a451a49183905254a15081a251a941903195a893a882a5928591a451a4918354a1a251a94195a893a882a591a451a49183954354a1 box17503_3_gram1073_run8_eq (run_from_eq row17503Orientation.signs 8 74 0xa932a9413290a2809130a310321093a8a09882959052a251a941903121509130a31095a893a892a8a098509882a5829591a49052a251a94190312150913095a893a85098928591a49052a9419031913095a893a85098928591a49052a941903195a893a8509882a5928591a491839052a251a94195a893a8509882a5928591a451a49183905254a15081a251a941903195a893a882a5928591a451a4918354a1a251a941 box17503_3_gram1073_run16_eq (run_from_eq row17503Orientation.signs 8 66 0xa932a9413290a2809130a310321093a8a09882959052a251a941903121509130a31095a893a892a8a098509882a5829591a49052a251a94190312150913095a893a85098928591a49052a9419031913095a893a85098928591a49052a941903195a893a8509882a5928591a491839052a251a94195a893a8509882a5928591a451a49183905254a15081a251a941903195a893a8 box17503_3_gram1073_run24_eq (run_from_eq row17503Orientation.signs 8 58 0xa932a9413290a2809130a310321093a8a09882959052a251a941903121509130a31095a893a892a8a098509882a5829591a49052a251a94190312150913095a893a85098928591a49052a9419031913095a893a85098928591a49052a941903195a893a8509882a5928591a491839052a251a94195a893a8509882a5928591a451a49183 box17503_3_gram1073_run32_eq (run_from_eq row17503Orientation.signs 8 50 0xa932a9413290a2809130a310321093a8a09882959052a251a941903121509130a31095a893a892a8a098509882a5829591a49052a251a94190312150913095a893a85098928591a49052a9419031913095a893a85098928591a49052a941903195a893a8509882a5928591a491839052a251a941 box17503_3_gram1073_run40_eq (run_from_eq row17503Orientation.signs 8 42 0xa932a9413290a2809130a310321093a8a09882959052a251a941903121509130a31095a893a892a8a098509882a5829591a49052a251a94190312150913095a893a85098928591a49052a9419031913095a893a85098928591a49052a941903195a893a8 box17503_3_gram1073_run48_eq (run_from_eq row17503Orientation.signs 8 34 0xa932a9413290a2809130a310321093a8a09882959052a251a941903121509130a31095a893a892a8a098509882a5829591a49052a251a94190312150913095a893a85098928591a49052a9419031913095a893a8 box17503_3_gram1073_run56_eq (run_from_eq row17503Orientation.signs 8 26 0xa932a9413290a2809130a310321093a8a09882959052a251a941903121509130a31095a893a892a8a098509882a5829591a49052a251a94190312150913095a893a85098 box17503_3_gram1073_run64_eq (run_from_eq row17503Orientation.signs 8 18 0xa932a9413290a2809130a310321093a8a09882959052a251a941903121509130a31095a893a892a8a098509882a5829591a49052 box17503_3_gram1073_run72_eq (run_from_eq row17503Orientation.signs 8 10 0xa932a9413290a2809130a310321093a8a09882959052a251a941903121509130a31095a8 box17503_3_gram1073_run80_eq (run_from_eq row17503Orientation.signs 8 2 0xa932a9413290a2809130a310321093a8a0988295 box17503_3_gram1073_run88_eq (box17503_3_gram1073_run96_eq))))))))))))

def box17503_3_gram1073 : Tree 11 := .close 98 0xa932a9413290a2809130a310321093a8a09882959052a251a941903121509130a31095a893a892a8a098509882a5829591a49052a251a94190312150913095a893a85098928591a49052a9419031913095a893a85098928591a49052a941903195a893a8509882a5928591a491839052a251a94195a893a8509882a5928591a451a49183905254a15081a251a941903195a893a882a5928591a451a4918354a1a251a94195a893a882a591a451a49183954354a1a251a94193a853a851a891a49183a941
private theorem box17503_3_gram1073_checked : box17503_3_gram1073.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1072_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram1073_run (by decide +kernel)

private def box17503_3_gram1074_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1072_right.bind (run row17503Orientation.signs 8 0x93a8a251a94151a4918354a193a851a884a1))).map Grid.toRows)
private def box17503_3_gram1074_run0 : Option (Grid 11) := box17503_3_gram1074_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1074_run0_eq : (box17503_3_gram1072_right.bind (run row17503Orientation.signs 8 0x93a8a251a94151a4918354a193a851a884a1)) = box17503_3_gram1074_run0 := by decide +kernel

private def box17503_3_gram1074_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1074_run0.bind (run row17503Orientation.signs 1 0x93a8))).map Grid.toRows)
private def box17503_3_gram1074_run8 : Option (Grid 11) := box17503_3_gram1074_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1074_run8_eq : (box17503_3_gram1074_run0.bind (run row17503Orientation.signs 1 0x93a8)) = box17503_3_gram1074_run8 := by decide +kernel

private theorem box17503_3_gram1074_run : box17503_3_gram1072_right.bind (run row17503Orientation.signs 9 0x93a8a251a94151a4918354a193a851a884a1) = box17503_3_gram1074_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x93a8a251a94151a4918354a193a851a884a1 box17503_3_gram1074_run0_eq (box17503_3_gram1074_run8_eq)

private def box17503_3_gram1074_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1074_run8 0 0 1 8 (183490397521799) false).map Grid.toRows)
private def box17503_3_gram1074_left : Option (Grid 11) := box17503_3_gram1074_leftRows.map Grid.ofRows
private theorem box17503_3_gram1074_left_eq : splitChild? row17503Orientation.signs box17503_3_gram1074_run8 0 0 1 8 (183490397521799) false = box17503_3_gram1074_left := by decide +kernel

private def box17503_3_gram1074_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1074_run8 0 0 1 8 (183490397521799) true).map Grid.toRows)
private def box17503_3_gram1074_right : Option (Grid 11) := box17503_3_gram1074_rightRows.map Grid.ofRows
private theorem box17503_3_gram1074_right_eq : splitChild? row17503Orientation.signs box17503_3_gram1074_run8 0 0 1 8 (183490397521799) true = box17503_3_gram1074_right := by decide +kernel

private def box17503_3_gram1075_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1074_left.bind (run row17503Orientation.signs 8 0x409880944093905295a893a89285a943954382a053a850a884a140a1a3814381a081508190318031))).map Grid.toRows)
private def box17503_3_gram1075_run0 : Option (Grid 11) := box17503_3_gram1075_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1075_run0_eq : (box17503_3_gram1074_left.bind (run row17503Orientation.signs 8 0x409880944093905295a893a89285a943954382a053a850a884a140a1a3814381a081508190318031)) = box17503_3_gram1075_run0 := by decide +kernel

private def box17503_3_gram1075_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1075_run0.bind (run row17503Orientation.signs 8 0x409880944093905295a893a89285a943954382a053a850a8))).map Grid.toRows)
private def box17503_3_gram1075_run8 : Option (Grid 11) := box17503_3_gram1075_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1075_run8_eq : (box17503_3_gram1075_run0.bind (run row17503Orientation.signs 8 0x409880944093905295a893a89285a943954382a053a850a8)) = box17503_3_gram1075_run8 := by decide +kernel

private def box17503_3_gram1075_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1075_run8.bind (run row17503Orientation.signs 4 0x4098809440939052))).map Grid.toRows)
private def box17503_3_gram1075_run16 : Option (Grid 11) := box17503_3_gram1075_run16Rows.map Grid.ofRows
private theorem box17503_3_gram1075_run16_eq : (box17503_3_gram1075_run8.bind (run row17503Orientation.signs 4 0x4098809440939052)) = box17503_3_gram1075_run16 := by decide +kernel

private theorem box17503_3_gram1075_run : box17503_3_gram1074_left.bind (run row17503Orientation.signs 20 0x409880944093905295a893a89285a943954382a053a850a884a140a1a3814381a081508190318031) = box17503_3_gram1075_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x409880944093905295a893a89285a943954382a053a850a884a140a1a3814381a081508190318031 box17503_3_gram1075_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x409880944093905295a893a89285a943954382a053a850a8 box17503_3_gram1075_run8_eq (box17503_3_gram1075_run16_eq))

def box17503_3_gram1075 : Tree 11 := .close 20 0x409880944093905295a893a89285a943954382a053a850a884a140a1a3814381a081508190318031
private theorem box17503_3_gram1075_checked : box17503_3_gram1075.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1074_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram1075_run (by decide +kernel)

private def box17503_3_gram1076_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1074_right.bind (run row17503Orientation.signs 8 0x843084204310421082a992a8409884a582a582958493a943905254a192a140a14381a251425190315031215095a893a853a851a891a48493a2939183a083a9439543a38153814381a08150818031))).map Grid.toRows)
private def box17503_3_gram1076_run0 : Option (Grid 11) := box17503_3_gram1076_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1076_run0_eq : (box17503_3_gram1074_right.bind (run row17503Orientation.signs 8 0x843084204310421082a992a8409884a582a582958493a943905254a192a140a14381a251425190315031215095a893a853a851a891a48493a2939183a083a9439543a38153814381a08150818031)) = box17503_3_gram1076_run0 := by decide +kernel

private def box17503_3_gram1076_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1076_run0.bind (run row17503Orientation.signs 8 0x843084204310421082a992a8409884a582a582958493a943905254a192a140a14381a251425190315031215095a893a853a851a891a48493a2939183a083))).map Grid.toRows)
private def box17503_3_gram1076_run8 : Option (Grid 11) := box17503_3_gram1076_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1076_run8_eq : (box17503_3_gram1076_run0.bind (run row17503Orientation.signs 8 0x843084204310421082a992a8409884a582a582958493a943905254a192a140a14381a251425190315031215095a893a853a851a891a48493a2939183a083)) = box17503_3_gram1076_run8 := by decide +kernel

private def box17503_3_gram1076_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1076_run8.bind (run row17503Orientation.signs 8 0x843084204310421082a992a8409884a582a582958493a943905254a192a140a14381a251425190315031215095a8))).map Grid.toRows)
private def box17503_3_gram1076_run16 : Option (Grid 11) := box17503_3_gram1076_run16Rows.map Grid.ofRows
private theorem box17503_3_gram1076_run16_eq : (box17503_3_gram1076_run8.bind (run row17503Orientation.signs 8 0x843084204310421082a992a8409884a582a582958493a943905254a192a140a14381a251425190315031215095a8)) = box17503_3_gram1076_run16 := by decide +kernel

private def box17503_3_gram1076_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1076_run16.bind (run row17503Orientation.signs 8 0x843084204310421082a992a8409884a582a582958493a943905254a192a1))).map Grid.toRows)
private def box17503_3_gram1076_run24 : Option (Grid 11) := box17503_3_gram1076_run24Rows.map Grid.ofRows
private theorem box17503_3_gram1076_run24_eq : (box17503_3_gram1076_run16.bind (run row17503Orientation.signs 8 0x843084204310421082a992a8409884a582a582958493a943905254a192a1)) = box17503_3_gram1076_run24 := by decide +kernel

private def box17503_3_gram1076_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1076_run24.bind (run row17503Orientation.signs 7 0x843084204310421082a992a84098))).map Grid.toRows)
private def box17503_3_gram1076_run32 : Option (Grid 11) := box17503_3_gram1076_run32Rows.map Grid.ofRows
private theorem box17503_3_gram1076_run32_eq : (box17503_3_gram1076_run24.bind (run row17503Orientation.signs 7 0x843084204310421082a992a84098)) = box17503_3_gram1076_run32 := by decide +kernel

private theorem box17503_3_gram1076_run : box17503_3_gram1074_right.bind (run row17503Orientation.signs 39 0x843084204310421082a992a8409884a582a582958493a943905254a192a140a14381a251425190315031215095a893a853a851a891a48493a2939183a083a9439543a38153814381a08150818031) = box17503_3_gram1076_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x843084204310421082a992a8409884a582a582958493a943905254a192a140a14381a251425190315031215095a893a853a851a891a48493a2939183a083a9439543a38153814381a08150818031 box17503_3_gram1076_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x843084204310421082a992a8409884a582a582958493a943905254a192a140a14381a251425190315031215095a893a853a851a891a48493a2939183a083 box17503_3_gram1076_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x843084204310421082a992a8409884a582a582958493a943905254a192a140a14381a251425190315031215095a8 box17503_3_gram1076_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x843084204310421082a992a8409884a582a582958493a943905254a192a1 box17503_3_gram1076_run24_eq (box17503_3_gram1076_run32_eq))))

def box17503_3_gram1076 : Tree 11 := .close 39 0x843084204310421082a992a8409884a582a582958493a943905254a192a140a14381a251425190315031215095a893a853a851a891a48493a2939183a083a9439543a38153814381a08150818031
private theorem box17503_3_gram1076_checked : box17503_3_gram1076.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1074_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram1076_run (by decide +kernel)

def box17503_3_gram1074 : Tree 11 := .split 9 0x93a8a251a94151a4918354a193a851a884a1 1 8 (183490397521799) box17503_3_gram1075 box17503_3_gram1076
private theorem box17503_3_gram1074_checked : box17503_3_gram1074.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1072_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram1074_run box17503_3_gram1074_left_eq box17503_3_gram1074_right_eq box17503_3_gram1075_checked box17503_3_gram1076_checked

def box17503_3_gram1072 : Tree 11 := .split 43 0x93a891a49183a94193a891a49183a94193a891a49183a94193a891a49183a94193a891a49183a94193a891a451a4918354a1a94193a891a451a4918354a14381a94193a884a591a451a454a1a94151a851a49183a371 8 10 (-28707957821540) box17503_3_gram1073 box17503_3_gram1074
private theorem box17503_3_gram1072_checked : box17503_3_gram1072.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1064_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram1072_run box17503_3_gram1072_left_eq box17503_3_gram1072_right_eq box17503_3_gram1073_checked box17503_3_gram1074_checked

def box17503_3_gram1064 : Tree 11 := .split 5 0x938191a451a451a89183 1 10 (157345831954457) box17503_3_gram1065 box17503_3_gram1072
private theorem box17503_3_gram1064_checked : box17503_3_gram1064.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1048_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram1064_run box17503_3_gram1064_left_eq box17503_3_gram1064_right_eq box17503_3_gram1065_checked box17503_3_gram1072_checked

def box17503_3_gram1048 : Tree 11 := .split 0 0x0 1 8 (171043600849265) box17503_3_gram1049 box17503_3_gram1064
theorem box17503_3_gram1048_checked : box17503_3_gram1048.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1047_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram1048_run box17503_3_gram1048_left_eq box17503_3_gram1048_right_eq box17503_3_gram1049_checked box17503_3_gram1064_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
