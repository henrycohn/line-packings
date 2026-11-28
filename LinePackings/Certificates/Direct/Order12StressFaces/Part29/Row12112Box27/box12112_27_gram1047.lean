module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.Bounds

/-! # Gram checks for row 12112 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_27_gram1047_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram921_right.bind (run row12112Orientation.signs 14 0x42103210213032102130321021303210613021303210603272302130))).map Grid.toRows)
private def box12112_27_gram1047_run0 : Option (Grid 12) := box12112_27_gram1047_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1047_run0_eq : (box12112_27_gram921_right.bind (run row12112Orientation.signs 14 0x42103210213032102130321021303210613021303210603272302130)) = box12112_27_gram1047_run0 := by decide +kernel

private theorem box12112_27_gram1047_run : box12112_27_gram921_right.bind (run row12112Orientation.signs 14 0x42103210213032102130321021303210613021303210603272302130) = box12112_27_gram1047_run0 :=
  box12112_27_gram1047_run0_eq

private def box12112_27_gram1047_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1047_run0 0 0 3 6 (67638120694270) false).map Grid.toRows)
private def box12112_27_gram1047_left : Option (Grid 12) := box12112_27_gram1047_leftRows.map Grid.ofRows
private theorem box12112_27_gram1047_left_eq : splitChild? row12112Orientation.signs box12112_27_gram1047_run0 0 0 3 6 (67638120694270) false = box12112_27_gram1047_left := by decide +kernel

private def box12112_27_gram1047_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1047_run0 0 0 3 6 (67638120694270) true).map Grid.toRows)
private def box12112_27_gram1047_right : Option (Grid 12) := box12112_27_gram1047_rightRows.map Grid.ofRows
private theorem box12112_27_gram1047_right_eq : splitChild? row12112Orientation.signs box12112_27_gram1047_run0 0 0 3 6 (67638120694270) true = box12112_27_gram1047_right := by decide +kernel

private theorem box12112_27_gram1048_run : box12112_27_gram1047_left.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram1047_left :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram1047_left

private def box12112_27_gram1048_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1047_left 0 0 2 8 (-73412560012547) false).map Grid.toRows)
private def box12112_27_gram1048_left : Option (Grid 12) := box12112_27_gram1048_leftRows.map Grid.ofRows
private theorem box12112_27_gram1048_left_eq : splitChild? row12112Orientation.signs box12112_27_gram1047_left 0 0 2 8 (-73412560012547) false = box12112_27_gram1048_left := by decide +kernel

private def box12112_27_gram1048_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1047_left 0 0 2 8 (-73412560012547) true).map Grid.toRows)
private def box12112_27_gram1048_right : Option (Grid 12) := box12112_27_gram1048_rightRows.map Grid.ofRows
private theorem box12112_27_gram1048_right_eq : splitChild? row12112Orientation.signs box12112_27_gram1047_left 0 0 2 8 (-73412560012547) true = box12112_27_gram1048_right := by decide +kernel

private def box12112_27_gram1049_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1048_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_27_gram1049_run0 : Option (Grid 12) := box12112_27_gram1049_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1049_run0_eq : (box12112_27_gram1048_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_27_gram1049_run0 := by decide +kernel

private theorem box12112_27_gram1049_run : box12112_27_gram1048_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_27_gram1049_run0 :=
  box12112_27_gram1049_run0_eq

private def box12112_27_gram1049_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1049_run0 0 0 3 6 (44084476504053) false).map Grid.toRows)
private def box12112_27_gram1049_left : Option (Grid 12) := box12112_27_gram1049_leftRows.map Grid.ofRows
private theorem box12112_27_gram1049_left_eq : splitChild? row12112Orientation.signs box12112_27_gram1049_run0 0 0 3 6 (44084476504053) false = box12112_27_gram1049_left := by decide +kernel

private def box12112_27_gram1049_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1049_run0 0 0 3 6 (44084476504053) true).map Grid.toRows)
private def box12112_27_gram1049_right : Option (Grid 12) := box12112_27_gram1049_rightRows.map Grid.ofRows
private theorem box12112_27_gram1049_right_eq : splitChild? row12112Orientation.signs box12112_27_gram1049_run0 0 0 3 6 (44084476504053) true = box12112_27_gram1049_right := by decide +kernel

private def box12112_27_gram1050_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1049_left.bind (run row12112Orientation.signs 5 0x42515132516265326132))).map Grid.toRows)
private def box12112_27_gram1050_run0 : Option (Grid 12) := box12112_27_gram1050_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1050_run0_eq : (box12112_27_gram1049_left.bind (run row12112Orientation.signs 5 0x42515132516265326132)) = box12112_27_gram1050_run0 := by decide +kernel

private theorem box12112_27_gram1050_run : box12112_27_gram1049_left.bind (run row12112Orientation.signs 5 0x42515132516265326132) = box12112_27_gram1050_run0 :=
  box12112_27_gram1050_run0_eq

private def box12112_27_gram1050_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1050_run0 0 0 2 8 (-96003797649718) false).map Grid.toRows)
private def box12112_27_gram1050_left : Option (Grid 12) := box12112_27_gram1050_leftRows.map Grid.ofRows
private theorem box12112_27_gram1050_left_eq : splitChild? row12112Orientation.signs box12112_27_gram1050_run0 0 0 2 8 (-96003797649718) false = box12112_27_gram1050_left := by decide +kernel

private def box12112_27_gram1050_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1050_run0 0 0 2 8 (-96003797649718) true).map Grid.toRows)
private def box12112_27_gram1050_right : Option (Grid 12) := box12112_27_gram1050_rightRows.map Grid.ofRows
private theorem box12112_27_gram1050_right_eq : splitChild? row12112Orientation.signs box12112_27_gram1050_run0 0 0 2 8 (-96003797649718) true = box12112_27_gram1050_right := by decide +kernel

private def box12112_27_gram1051_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1050_left.bind (run row12112Orientation.signs 4 0x9271728386328132))).map Grid.toRows)
private def box12112_27_gram1051_run0 : Option (Grid 12) := box12112_27_gram1051_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1051_run0_eq : (box12112_27_gram1050_left.bind (run row12112Orientation.signs 4 0x9271728386328132)) = box12112_27_gram1051_run0 := by decide +kernel

private theorem box12112_27_gram1051_run : box12112_27_gram1050_left.bind (run row12112Orientation.signs 4 0x9271728386328132) = box12112_27_gram1051_run0 :=
  box12112_27_gram1051_run0_eq

private def box12112_27_gram1051_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1051_run0 0 0 3 6 (32307654408944) false).map Grid.toRows)
private def box12112_27_gram1051_left : Option (Grid 12) := box12112_27_gram1051_leftRows.map Grid.ofRows
private theorem box12112_27_gram1051_left_eq : splitChild? row12112Orientation.signs box12112_27_gram1051_run0 0 0 3 6 (32307654408944) false = box12112_27_gram1051_left := by decide +kernel

private def box12112_27_gram1051_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1051_run0 0 0 3 6 (32307654408944) true).map Grid.toRows)
private def box12112_27_gram1051_right : Option (Grid 12) := box12112_27_gram1051_rightRows.map Grid.ofRows
private theorem box12112_27_gram1051_right_eq : splitChild? row12112Orientation.signs box12112_27_gram1051_run0 0 0 3 6 (32307654408944) true = box12112_27_gram1051_right := by decide +kernel

private def box12112_27_gram1052_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1051_left.bind (run row12112Orientation.signs 1 0x8673))).map Grid.toRows)
private def box12112_27_gram1052_run0 : Option (Grid 12) := box12112_27_gram1052_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1052_run0_eq : (box12112_27_gram1051_left.bind (run row12112Orientation.signs 1 0x8673)) = box12112_27_gram1052_run0 := by decide +kernel

private theorem box12112_27_gram1052_run : box12112_27_gram1051_left.bind (run row12112Orientation.signs 1 0x8673) = box12112_27_gram1052_run0 :=
  box12112_27_gram1052_run0_eq

private def box12112_27_gram1052_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1052_run0 0 0 2 8 (-107299416468304) false).map Grid.toRows)
private def box12112_27_gram1052_left : Option (Grid 12) := box12112_27_gram1052_leftRows.map Grid.ofRows
private theorem box12112_27_gram1052_left_eq : splitChild? row12112Orientation.signs box12112_27_gram1052_run0 0 0 2 8 (-107299416468304) false = box12112_27_gram1052_left := by decide +kernel

private def box12112_27_gram1052_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1052_run0 0 0 2 8 (-107299416468304) true).map Grid.toRows)
private def box12112_27_gram1052_right : Option (Grid 12) := box12112_27_gram1052_rightRows.map Grid.ofRows
private theorem box12112_27_gram1052_right_eq : splitChild? row12112Orientation.signs box12112_27_gram1052_run0 0 0 2 8 (-107299416468304) true = box12112_27_gram1052_right := by decide +kernel

private def box12112_27_gram1053_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1052_left.bind (run row12112Orientation.signs 3 0x829692868632))).map Grid.toRows)
private def box12112_27_gram1053_run0 : Option (Grid 12) := box12112_27_gram1053_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1053_run0_eq : (box12112_27_gram1052_left.bind (run row12112Orientation.signs 3 0x829692868632)) = box12112_27_gram1053_run0 := by decide +kernel

private theorem box12112_27_gram1053_run : box12112_27_gram1052_left.bind (run row12112Orientation.signs 3 0x829692868632) = box12112_27_gram1053_run0 :=
  box12112_27_gram1053_run0_eq

def box12112_27_gram1053 : Tree 12 := .close 3 0x829692868632
private theorem box12112_27_gram1053_checked : box12112_27_gram1053.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1052_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram1053_run (by decide +kernel)

private def box12112_27_gram1054_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1052_right.bind (run row12112Orientation.signs 2 0x91839362))).map Grid.toRows)
private def box12112_27_gram1054_run0 : Option (Grid 12) := box12112_27_gram1054_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1054_run0_eq : (box12112_27_gram1052_right.bind (run row12112Orientation.signs 2 0x91839362)) = box12112_27_gram1054_run0 := by decide +kernel

private theorem box12112_27_gram1054_run : box12112_27_gram1052_right.bind (run row12112Orientation.signs 2 0x91839362) = box12112_27_gram1054_run0 :=
  box12112_27_gram1054_run0_eq

private def box12112_27_gram1054_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1054_run0 0 0 2 3 (98102843639953) false).map Grid.toRows)
private def box12112_27_gram1054_left : Option (Grid 12) := box12112_27_gram1054_leftRows.map Grid.ofRows
private theorem box12112_27_gram1054_left_eq : splitChild? row12112Orientation.signs box12112_27_gram1054_run0 0 0 2 3 (98102843639953) false = box12112_27_gram1054_left := by decide +kernel

private def box12112_27_gram1054_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1054_run0 0 0 2 3 (98102843639953) true).map Grid.toRows)
private def box12112_27_gram1054_right : Option (Grid 12) := box12112_27_gram1054_rightRows.map Grid.ofRows
private theorem box12112_27_gram1054_right_eq : splitChild? row12112Orientation.signs box12112_27_gram1054_run0 0 0 2 3 (98102843639953) true = box12112_27_gram1054_right := by decide +kernel

private def box12112_27_gram1055_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1054_left.bind (run row12112Orientation.signs 8 0x61946430403143214310603240212130))).map Grid.toRows)
private def box12112_27_gram1055_run0 : Option (Grid 12) := box12112_27_gram1055_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1055_run0_eq : (box12112_27_gram1054_left.bind (run row12112Orientation.signs 8 0x61946430403143214310603240212130)) = box12112_27_gram1055_run0 := by decide +kernel

private theorem box12112_27_gram1055_run : box12112_27_gram1054_left.bind (run row12112Orientation.signs 8 0x61946430403143214310603240212130) = box12112_27_gram1055_run0 :=
  box12112_27_gram1055_run0_eq

def box12112_27_gram1055 : Tree 12 := .close 8 0x61946430403143214310603240212130
private theorem box12112_27_gram1055_checked : box12112_27_gram1055.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1054_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram1055_run (by decide +kernel)

private def box12112_27_gram1056_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1054_right.bind (run row12112Orientation.signs 6 0x803282969286863292712130))).map Grid.toRows)
private def box12112_27_gram1056_run0 : Option (Grid 12) := box12112_27_gram1056_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1056_run0_eq : (box12112_27_gram1054_right.bind (run row12112Orientation.signs 6 0x803282969286863292712130)) = box12112_27_gram1056_run0 := by decide +kernel

private theorem box12112_27_gram1056_run : box12112_27_gram1054_right.bind (run row12112Orientation.signs 6 0x803282969286863292712130) = box12112_27_gram1056_run0 :=
  box12112_27_gram1056_run0_eq

def box12112_27_gram1056 : Tree 12 := .close 6 0x803282969286863292712130
private theorem box12112_27_gram1056_checked : box12112_27_gram1056.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1054_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram1056_run (by decide +kernel)

def box12112_27_gram1054 : Tree 12 := .split 2 0x91839362 2 3 (98102843639953) box12112_27_gram1055 box12112_27_gram1056
private theorem box12112_27_gram1054_checked : box12112_27_gram1054.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1052_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram1054_run box12112_27_gram1054_left_eq box12112_27_gram1054_right_eq box12112_27_gram1055_checked box12112_27_gram1056_checked

def box12112_27_gram1052 : Tree 12 := .split 1 0x8673 2 8 (-107299416468304) box12112_27_gram1053 box12112_27_gram1054
private theorem box12112_27_gram1052_checked : box12112_27_gram1052.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1051_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram1052_run box12112_27_gram1052_left_eq box12112_27_gram1052_right_eq box12112_27_gram1053_checked box12112_27_gram1054_checked

private def box12112_27_gram1057_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1051_right.bind (run row12112Orientation.signs 9 0x869090717063768391838673936290626032))).map Grid.toRows)
private def box12112_27_gram1057_run0 : Option (Grid 12) := box12112_27_gram1057_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1057_run0_eq : (box12112_27_gram1051_right.bind (run row12112Orientation.signs 9 0x869090717063768391838673936290626032)) = box12112_27_gram1057_run0 := by decide +kernel

private theorem box12112_27_gram1057_run : box12112_27_gram1051_right.bind (run row12112Orientation.signs 9 0x869090717063768391838673936290626032) = box12112_27_gram1057_run0 :=
  box12112_27_gram1057_run0_eq

private def box12112_27_gram1057_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1057_run0 0 0 2 8 (-107299416468304) false).map Grid.toRows)
private def box12112_27_gram1057_left : Option (Grid 12) := box12112_27_gram1057_leftRows.map Grid.ofRows
private theorem box12112_27_gram1057_left_eq : splitChild? row12112Orientation.signs box12112_27_gram1057_run0 0 0 2 8 (-107299416468304) false = box12112_27_gram1057_left := by decide +kernel

private def box12112_27_gram1057_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1057_run0 0 0 2 8 (-107299416468304) true).map Grid.toRows)
private def box12112_27_gram1057_right : Option (Grid 12) := box12112_27_gram1057_rightRows.map Grid.ofRows
private theorem box12112_27_gram1057_right_eq : splitChild? row12112Orientation.signs box12112_27_gram1057_run0 0 0 2 8 (-107299416468304) true = box12112_27_gram1057_right := by decide +kernel

private def box12112_27_gram1058_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1057_left.bind (run row12112Orientation.signs 7 0x9721928672839183718386328132))).map Grid.toRows)
private def box12112_27_gram1058_run0 : Option (Grid 12) := box12112_27_gram1058_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1058_run0_eq : (box12112_27_gram1057_left.bind (run row12112Orientation.signs 7 0x9721928672839183718386328132)) = box12112_27_gram1058_run0 := by decide +kernel

private theorem box12112_27_gram1058_run : box12112_27_gram1057_left.bind (run row12112Orientation.signs 7 0x9721928672839183718386328132) = box12112_27_gram1058_run0 :=
  box12112_27_gram1058_run0_eq

def box12112_27_gram1058 : Tree 12 := .close 7 0x9721928672839183718386328132
private theorem box12112_27_gram1058_checked : box12112_27_gram1058.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1057_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram1058_run (by decide +kernel)

private theorem box12112_27_gram1059_run : box12112_27_gram1057_right.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram1057_right :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram1057_right

private def box12112_27_gram1059_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1057_right 0 0 2 3 (98102843639953) false).map Grid.toRows)
private def box12112_27_gram1059_left : Option (Grid 12) := box12112_27_gram1059_leftRows.map Grid.ofRows
private theorem box12112_27_gram1059_left_eq : splitChild? row12112Orientation.signs box12112_27_gram1057_right 0 0 2 3 (98102843639953) false = box12112_27_gram1059_left := by decide +kernel

private def box12112_27_gram1059_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1057_right 0 0 2 3 (98102843639953) true).map Grid.toRows)
private def box12112_27_gram1059_right : Option (Grid 12) := box12112_27_gram1059_rightRows.map Grid.ofRows
private theorem box12112_27_gram1059_right_eq : splitChild? row12112Orientation.signs box12112_27_gram1057_right 0 0 2 3 (98102843639953) true = box12112_27_gram1059_right := by decide +kernel

private def box12112_27_gram1060_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1059_left.bind (run row12112Orientation.signs 7 0x6194643040314321431040212130))).map Grid.toRows)
private def box12112_27_gram1060_run0 : Option (Grid 12) := box12112_27_gram1060_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1060_run0_eq : (box12112_27_gram1059_left.bind (run row12112Orientation.signs 7 0x6194643040314321431040212130)) = box12112_27_gram1060_run0 := by decide +kernel

private theorem box12112_27_gram1060_run : box12112_27_gram1059_left.bind (run row12112Orientation.signs 7 0x6194643040314321431040212130) = box12112_27_gram1060_run0 :=
  box12112_27_gram1060_run0_eq

def box12112_27_gram1060 : Tree 12 := .close 7 0x6194643040314321431040212130
private theorem box12112_27_gram1060_checked : box12112_27_gram1060.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1059_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram1060_run (by decide +kernel)

private def box12112_27_gram1061_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1059_right.bind (run row12112Orientation.signs 15 0x819681939183869293829362927121309286728391837183863281326132))).map Grid.toRows)
private def box12112_27_gram1061_run0 : Option (Grid 12) := box12112_27_gram1061_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1061_run0_eq : (box12112_27_gram1059_right.bind (run row12112Orientation.signs 15 0x819681939183869293829362927121309286728391837183863281326132)) = box12112_27_gram1061_run0 := by decide +kernel

private theorem box12112_27_gram1061_run : box12112_27_gram1059_right.bind (run row12112Orientation.signs 15 0x819681939183869293829362927121309286728391837183863281326132) = box12112_27_gram1061_run0 :=
  box12112_27_gram1061_run0_eq

def box12112_27_gram1061 : Tree 12 := .close 15 0x819681939183869293829362927121309286728391837183863281326132
private theorem box12112_27_gram1061_checked : box12112_27_gram1061.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1059_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram1061_run (by decide +kernel)

def box12112_27_gram1059 : Tree 12 := .split 0 0x0 2 3 (98102843639953) box12112_27_gram1060 box12112_27_gram1061
private theorem box12112_27_gram1059_checked : box12112_27_gram1059.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1057_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram1059_run box12112_27_gram1059_left_eq box12112_27_gram1059_right_eq box12112_27_gram1060_checked box12112_27_gram1061_checked

def box12112_27_gram1057 : Tree 12 := .split 9 0x869090717063768391838673936290626032 2 8 (-107299416468304) box12112_27_gram1058 box12112_27_gram1059
private theorem box12112_27_gram1057_checked : box12112_27_gram1057.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1051_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram1057_run box12112_27_gram1057_left_eq box12112_27_gram1057_right_eq box12112_27_gram1058_checked box12112_27_gram1059_checked

def box12112_27_gram1051 : Tree 12 := .split 4 0x9271728386328132 3 6 (32307654408944) box12112_27_gram1052 box12112_27_gram1057
private theorem box12112_27_gram1051_checked : box12112_27_gram1051.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1050_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram1051_run box12112_27_gram1051_left_eq box12112_27_gram1051_right_eq box12112_27_gram1052_checked box12112_27_gram1057_checked

private def box12112_27_gram1062_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1050_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_27_gram1062_run0 : Option (Grid 12) := box12112_27_gram1062_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1062_run0_eq : (box12112_27_gram1050_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_27_gram1062_run0 := by decide +kernel

private theorem box12112_27_gram1062_run : box12112_27_gram1050_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_27_gram1062_run0 :=
  box12112_27_gram1062_run0_eq

private def box12112_27_gram1062_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1062_run0 0 0 3 6 (32307654408944) false).map Grid.toRows)
private def box12112_27_gram1062_left : Option (Grid 12) := box12112_27_gram1062_leftRows.map Grid.ofRows
private theorem box12112_27_gram1062_left_eq : splitChild? row12112Orientation.signs box12112_27_gram1062_run0 0 0 3 6 (32307654408944) false = box12112_27_gram1062_left := by decide +kernel

private def box12112_27_gram1062_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1062_run0 0 0 3 6 (32307654408944) true).map Grid.toRows)
private def box12112_27_gram1062_right : Option (Grid 12) := box12112_27_gram1062_rightRows.map Grid.ofRows
private theorem box12112_27_gram1062_right_eq : splitChild? row12112Orientation.signs box12112_27_gram1062_run0 0 0 3 6 (32307654408944) true = box12112_27_gram1062_right := by decide +kernel

private def box12112_27_gram1063_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1062_left.bind (run row12112Orientation.signs 1 0x6132))).map Grid.toRows)
private def box12112_27_gram1063_run0 : Option (Grid 12) := box12112_27_gram1063_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1063_run0_eq : (box12112_27_gram1062_left.bind (run row12112Orientation.signs 1 0x6132)) = box12112_27_gram1063_run0 := by decide +kernel

private theorem box12112_27_gram1063_run : box12112_27_gram1062_left.bind (run row12112Orientation.signs 1 0x6132) = box12112_27_gram1063_run0 :=
  box12112_27_gram1063_run0_eq

private def box12112_27_gram1063_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1063_run0 0 0 2 8 (-84708178831133) false).map Grid.toRows)
private def box12112_27_gram1063_left : Option (Grid 12) := box12112_27_gram1063_leftRows.map Grid.ofRows
private theorem box12112_27_gram1063_left_eq : splitChild? row12112Orientation.signs box12112_27_gram1063_run0 0 0 2 8 (-84708178831133) false = box12112_27_gram1063_left := by decide +kernel

private def box12112_27_gram1063_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1063_run0 0 0 2 8 (-84708178831133) true).map Grid.toRows)
private def box12112_27_gram1063_right : Option (Grid 12) := box12112_27_gram1063_rightRows.map Grid.ofRows
private theorem box12112_27_gram1063_right_eq : splitChild? row12112Orientation.signs box12112_27_gram1063_run0 0 0 2 8 (-84708178831133) true = box12112_27_gram1063_right := by decide +kernel

private theorem box12112_27_gram1064_run : box12112_27_gram1063_left.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram1063_left :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram1063_left

private def box12112_27_gram1064_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1063_left 0 0 2 3 (98102843639953) false).map Grid.toRows)
private def box12112_27_gram1064_left : Option (Grid 12) := box12112_27_gram1064_leftRows.map Grid.ofRows
private theorem box12112_27_gram1064_left_eq : splitChild? row12112Orientation.signs box12112_27_gram1063_left 0 0 2 3 (98102843639953) false = box12112_27_gram1064_left := by decide +kernel

private def box12112_27_gram1064_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1063_left 0 0 2 3 (98102843639953) true).map Grid.toRows)
private def box12112_27_gram1064_right : Option (Grid 12) := box12112_27_gram1064_rightRows.map Grid.ofRows
private theorem box12112_27_gram1064_right_eq : splitChild? row12112Orientation.signs box12112_27_gram1063_left 0 0 2 3 (98102843639953) true = box12112_27_gram1064_right := by decide +kernel

private def box12112_27_gram1065_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1064_left.bind (run row12112Orientation.signs 14 0x61946483845386328621432143105382918286528132927140212130))).map Grid.toRows)
private def box12112_27_gram1065_run0 : Option (Grid 12) := box12112_27_gram1065_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1065_run0_eq : (box12112_27_gram1064_left.bind (run row12112Orientation.signs 14 0x61946483845386328621432143105382918286528132927140212130)) = box12112_27_gram1065_run0 := by decide +kernel

private theorem box12112_27_gram1065_run : box12112_27_gram1064_left.bind (run row12112Orientation.signs 14 0x61946483845386328621432143105382918286528132927140212130) = box12112_27_gram1065_run0 :=
  box12112_27_gram1065_run0_eq

def box12112_27_gram1065 : Tree 12 := .close 14 0x61946483845386328621432143105382918286528132927140212130
private theorem box12112_27_gram1065_checked : box12112_27_gram1065.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1064_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram1065_run (by decide +kernel)

private def box12112_27_gram1066_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1064_right.bind (run row12112Orientation.signs 17 0x91649183816393628632613264304031432121304310421032106032927140212130))).map Grid.toRows)
private def box12112_27_gram1066_run0 : Option (Grid 12) := box12112_27_gram1066_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1066_run0_eq : (box12112_27_gram1064_right.bind (run row12112Orientation.signs 17 0x91649183816393628632613264304031432121304310421032106032927140212130)) = box12112_27_gram1066_run0 := by decide +kernel

private theorem box12112_27_gram1066_run : box12112_27_gram1064_right.bind (run row12112Orientation.signs 17 0x91649183816393628632613264304031432121304310421032106032927140212130) = box12112_27_gram1066_run0 :=
  box12112_27_gram1066_run0_eq

def box12112_27_gram1066 : Tree 12 := .close 17 0x91649183816393628632613264304031432121304310421032106032927140212130
private theorem box12112_27_gram1066_checked : box12112_27_gram1066.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1064_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram1066_run (by decide +kernel)

def box12112_27_gram1064 : Tree 12 := .split 0 0x0 2 3 (98102843639953) box12112_27_gram1065 box12112_27_gram1066
private theorem box12112_27_gram1064_checked : box12112_27_gram1064.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1063_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram1064_run box12112_27_gram1064_left_eq box12112_27_gram1064_right_eq box12112_27_gram1065_checked box12112_27_gram1066_checked

private def box12112_27_gram1067_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1063_right.bind (run row12112Orientation.signs 13 0x6194648384539182927143214310863286214021428586528132))).map Grid.toRows)
private def box12112_27_gram1067_run0 : Option (Grid 12) := box12112_27_gram1067_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1067_run0_eq : (box12112_27_gram1063_right.bind (run row12112Orientation.signs 13 0x6194648384539182927143214310863286214021428586528132)) = box12112_27_gram1067_run0 := by decide +kernel

private theorem box12112_27_gram1067_run : box12112_27_gram1063_right.bind (run row12112Orientation.signs 13 0x6194648384539182927143214310863286214021428586528132) = box12112_27_gram1067_run0 :=
  box12112_27_gram1067_run0_eq

def box12112_27_gram1067 : Tree 12 := .close 13 0x6194648384539182927143214310863286214021428586528132
private theorem box12112_27_gram1067_checked : box12112_27_gram1067.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1063_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram1067_run (by decide +kernel)

def box12112_27_gram1063 : Tree 12 := .split 1 0x6132 2 8 (-84708178831133) box12112_27_gram1064 box12112_27_gram1067
private theorem box12112_27_gram1063_checked : box12112_27_gram1063.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1062_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram1063_run box12112_27_gram1063_left_eq box12112_27_gram1063_right_eq box12112_27_gram1064_checked box12112_27_gram1067_checked

private def box12112_27_gram1068_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1062_right.bind (run row12112Orientation.signs 1 0x6132))).map Grid.toRows)
private def box12112_27_gram1068_run0 : Option (Grid 12) := box12112_27_gram1068_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1068_run0_eq : (box12112_27_gram1062_right.bind (run row12112Orientation.signs 1 0x6132)) = box12112_27_gram1068_run0 := by decide +kernel

private theorem box12112_27_gram1068_run : box12112_27_gram1062_right.bind (run row12112Orientation.signs 1 0x6132) = box12112_27_gram1068_run0 :=
  box12112_27_gram1068_run0_eq

private def box12112_27_gram1068_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1068_run0 0 0 2 8 (-84708178831133) false).map Grid.toRows)
private def box12112_27_gram1068_left : Option (Grid 12) := box12112_27_gram1068_leftRows.map Grid.ofRows
private theorem box12112_27_gram1068_left_eq : splitChild? row12112Orientation.signs box12112_27_gram1068_run0 0 0 2 8 (-84708178831133) false = box12112_27_gram1068_left := by decide +kernel

private def box12112_27_gram1068_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1068_run0 0 0 2 8 (-84708178831133) true).map Grid.toRows)
private def box12112_27_gram1068_right : Option (Grid 12) := box12112_27_gram1068_rightRows.map Grid.ofRows
private theorem box12112_27_gram1068_right_eq : splitChild? row12112Orientation.signs box12112_27_gram1068_run0 0 0 2 8 (-84708178831133) true = box12112_27_gram1068_right := by decide +kernel

private theorem box12112_27_gram1069_run : box12112_27_gram1068_left.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram1068_left :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram1068_left

private def box12112_27_gram1069_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1068_left 0 0 2 3 (98102843639953) false).map Grid.toRows)
private def box12112_27_gram1069_left : Option (Grid 12) := box12112_27_gram1069_leftRows.map Grid.ofRows
private theorem box12112_27_gram1069_left_eq : splitChild? row12112Orientation.signs box12112_27_gram1068_left 0 0 2 3 (98102843639953) false = box12112_27_gram1069_left := by decide +kernel

private def box12112_27_gram1069_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1068_left 0 0 2 3 (98102843639953) true).map Grid.toRows)
private def box12112_27_gram1069_right : Option (Grid 12) := box12112_27_gram1069_rightRows.map Grid.ofRows
private theorem box12112_27_gram1069_right_eq : splitChild? row12112Orientation.signs box12112_27_gram1068_left 0 0 2 3 (98102843639953) true = box12112_27_gram1069_right := by decide +kernel

private def box12112_27_gram1070_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1069_left.bind (run row12112Orientation.signs 14 0x61946481843186214321431091839362865281326132927140212130))).map Grid.toRows)
private def box12112_27_gram1070_run0 : Option (Grid 12) := box12112_27_gram1070_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1070_run0_eq : (box12112_27_gram1069_left.bind (run row12112Orientation.signs 14 0x61946481843186214321431091839362865281326132927140212130)) = box12112_27_gram1070_run0 := by decide +kernel

private theorem box12112_27_gram1070_run : box12112_27_gram1069_left.bind (run row12112Orientation.signs 14 0x61946481843186214321431091839362865281326132927140212130) = box12112_27_gram1070_run0 :=
  box12112_27_gram1070_run0_eq

def box12112_27_gram1070 : Tree 12 := .close 14 0x61946481843186214321431091839362865281326132927140212130
private theorem box12112_27_gram1070_checked : box12112_27_gram1070.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1069_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram1070_run (by decide +kernel)

private def box12112_27_gram1071_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1069_right.bind (run row12112Orientation.signs 17 0x91649183936281326132643021304063403143214310421032106032927140212130))).map Grid.toRows)
private def box12112_27_gram1071_run0 : Option (Grid 12) := box12112_27_gram1071_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1071_run0_eq : (box12112_27_gram1069_right.bind (run row12112Orientation.signs 17 0x91649183936281326132643021304063403143214310421032106032927140212130)) = box12112_27_gram1071_run0 := by decide +kernel

private theorem box12112_27_gram1071_run : box12112_27_gram1069_right.bind (run row12112Orientation.signs 17 0x91649183936281326132643021304063403143214310421032106032927140212130) = box12112_27_gram1071_run0 :=
  box12112_27_gram1071_run0_eq

def box12112_27_gram1071 : Tree 12 := .close 17 0x91649183936281326132643021304063403143214310421032106032927140212130
private theorem box12112_27_gram1071_checked : box12112_27_gram1071.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1069_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram1071_run (by decide +kernel)

def box12112_27_gram1069 : Tree 12 := .split 0 0x0 2 3 (98102843639953) box12112_27_gram1070 box12112_27_gram1071
private theorem box12112_27_gram1069_checked : box12112_27_gram1069.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1068_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram1069_run box12112_27_gram1069_left_eq box12112_27_gram1069_right_eq box12112_27_gram1070_checked box12112_27_gram1071_checked

private def box12112_27_gram1072_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1068_right.bind (run row12112Orientation.signs 13 0x6194918264818431432143109286863286214021428586528132))).map Grid.toRows)
private def box12112_27_gram1072_run0 : Option (Grid 12) := box12112_27_gram1072_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1072_run0_eq : (box12112_27_gram1068_right.bind (run row12112Orientation.signs 13 0x6194918264818431432143109286863286214021428586528132)) = box12112_27_gram1072_run0 := by decide +kernel

private theorem box12112_27_gram1072_run : box12112_27_gram1068_right.bind (run row12112Orientation.signs 13 0x6194918264818431432143109286863286214021428586528132) = box12112_27_gram1072_run0 :=
  box12112_27_gram1072_run0_eq

def box12112_27_gram1072 : Tree 12 := .close 13 0x6194918264818431432143109286863286214021428586528132
private theorem box12112_27_gram1072_checked : box12112_27_gram1072.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1068_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram1072_run (by decide +kernel)

def box12112_27_gram1068 : Tree 12 := .split 1 0x6132 2 8 (-84708178831133) box12112_27_gram1069 box12112_27_gram1072
private theorem box12112_27_gram1068_checked : box12112_27_gram1068.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1062_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram1068_run box12112_27_gram1068_left_eq box12112_27_gram1068_right_eq box12112_27_gram1069_checked box12112_27_gram1072_checked

def box12112_27_gram1062 : Tree 12 := .split 1 0x4285 3 6 (32307654408944) box12112_27_gram1063 box12112_27_gram1068
private theorem box12112_27_gram1062_checked : box12112_27_gram1062.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1050_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram1062_run box12112_27_gram1062_left_eq box12112_27_gram1062_right_eq box12112_27_gram1063_checked box12112_27_gram1068_checked

def box12112_27_gram1050 : Tree 12 := .split 5 0x42515132516265326132 2 8 (-96003797649718) box12112_27_gram1051 box12112_27_gram1062
private theorem box12112_27_gram1050_checked : box12112_27_gram1050.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1049_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram1050_run box12112_27_gram1050_left_eq box12112_27_gram1050_right_eq box12112_27_gram1051_checked box12112_27_gram1062_checked

private def box12112_27_gram1073_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1049_right.bind (run row12112Orientation.signs 10 0x4251916393625132927151205062653261326032))).map Grid.toRows)
private def box12112_27_gram1073_run0 : Option (Grid 12) := box12112_27_gram1073_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1073_run0_eq : (box12112_27_gram1049_right.bind (run row12112Orientation.signs 10 0x4251916393625132927151205062653261326032)) = box12112_27_gram1073_run0 := by decide +kernel

private theorem box12112_27_gram1073_run : box12112_27_gram1049_right.bind (run row12112Orientation.signs 10 0x4251916393625132927151205062653261326032) = box12112_27_gram1073_run0 :=
  box12112_27_gram1073_run0_eq

private def box12112_27_gram1073_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1073_run0 0 0 2 8 (-96003797649718) false).map Grid.toRows)
private def box12112_27_gram1073_left : Option (Grid 12) := box12112_27_gram1073_leftRows.map Grid.ofRows
private theorem box12112_27_gram1073_left_eq : splitChild? row12112Orientation.signs box12112_27_gram1073_run0 0 0 2 8 (-96003797649718) false = box12112_27_gram1073_left := by decide +kernel

private def box12112_27_gram1073_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1073_run0 0 0 2 8 (-96003797649718) true).map Grid.toRows)
private def box12112_27_gram1073_right : Option (Grid 12) := box12112_27_gram1073_rightRows.map Grid.ofRows
private theorem box12112_27_gram1073_right_eq : splitChild? row12112Orientation.signs box12112_27_gram1073_run0 0 0 2 8 (-96003797649718) true = box12112_27_gram1073_right := by decide +kernel

private def box12112_27_gram1074_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1073_left.bind (run row12112Orientation.signs 2 0x92717283))).map Grid.toRows)
private def box12112_27_gram1074_run0 : Option (Grid 12) := box12112_27_gram1074_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1074_run0_eq : (box12112_27_gram1073_left.bind (run row12112Orientation.signs 2 0x92717283)) = box12112_27_gram1074_run0 := by decide +kernel

private theorem box12112_27_gram1074_run : box12112_27_gram1073_left.bind (run row12112Orientation.signs 2 0x92717283) = box12112_27_gram1074_run0 :=
  box12112_27_gram1074_run0_eq

private def box12112_27_gram1074_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1074_run0 0 0 3 6 (55861298599161) false).map Grid.toRows)
private def box12112_27_gram1074_left : Option (Grid 12) := box12112_27_gram1074_leftRows.map Grid.ofRows
private theorem box12112_27_gram1074_left_eq : splitChild? row12112Orientation.signs box12112_27_gram1074_run0 0 0 3 6 (55861298599161) false = box12112_27_gram1074_left := by decide +kernel

private def box12112_27_gram1074_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1074_run0 0 0 3 6 (55861298599161) true).map Grid.toRows)
private def box12112_27_gram1074_right : Option (Grid 12) := box12112_27_gram1074_rightRows.map Grid.ofRows
private theorem box12112_27_gram1074_right_eq : splitChild? row12112Orientation.signs box12112_27_gram1074_run0 0 0 3 6 (55861298599161) true = box12112_27_gram1074_right := by decide +kernel

private def box12112_27_gram1075_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1074_left.bind (run row12112Orientation.signs 8 0x86909071867370639162906276326132))).map Grid.toRows)
private def box12112_27_gram1075_run0 : Option (Grid 12) := box12112_27_gram1075_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1075_run0_eq : (box12112_27_gram1074_left.bind (run row12112Orientation.signs 8 0x86909071867370639162906276326132)) = box12112_27_gram1075_run0 := by decide +kernel

private theorem box12112_27_gram1075_run : box12112_27_gram1074_left.bind (run row12112Orientation.signs 8 0x86909071867370639162906276326132) = box12112_27_gram1075_run0 :=
  box12112_27_gram1075_run0_eq

private def box12112_27_gram1075_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1075_run0 0 0 2 8 (-107299416468304) false).map Grid.toRows)
private def box12112_27_gram1075_left : Option (Grid 12) := box12112_27_gram1075_leftRows.map Grid.ofRows
private theorem box12112_27_gram1075_left_eq : splitChild? row12112Orientation.signs box12112_27_gram1075_run0 0 0 2 8 (-107299416468304) false = box12112_27_gram1075_left := by decide +kernel

private def box12112_27_gram1075_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1075_run0 0 0 2 8 (-107299416468304) true).map Grid.toRows)
private def box12112_27_gram1075_right : Option (Grid 12) := box12112_27_gram1075_rightRows.map Grid.ofRows
private theorem box12112_27_gram1075_right_eq : splitChild? row12112Orientation.signs box12112_27_gram1075_run0 0 0 2 8 (-107299416468304) true = box12112_27_gram1075_right := by decide +kernel

private def box12112_27_gram1076_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1075_left.bind (run row12112Orientation.signs 13 0x8196819391838692938293629271928672839183718386328132))).map Grid.toRows)
private def box12112_27_gram1076_run0 : Option (Grid 12) := box12112_27_gram1076_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1076_run0_eq : (box12112_27_gram1075_left.bind (run row12112Orientation.signs 13 0x8196819391838692938293629271928672839183718386328132)) = box12112_27_gram1076_run0 := by decide +kernel

private theorem box12112_27_gram1076_run : box12112_27_gram1075_left.bind (run row12112Orientation.signs 13 0x8196819391838692938293629271928672839183718386328132) = box12112_27_gram1076_run0 :=
  box12112_27_gram1076_run0_eq

def box12112_27_gram1076 : Tree 12 := .close 13 0x8196819391838692938293629271928672839183718386328132
private theorem box12112_27_gram1076_checked : box12112_27_gram1076.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1075_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram1076_run (by decide +kernel)

private theorem box12112_27_gram1077_run : box12112_27_gram1075_right.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram1075_right :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram1075_right

private def box12112_27_gram1077_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1075_right 0 0 2 3 (98102843639953) false).map Grid.toRows)
private def box12112_27_gram1077_left : Option (Grid 12) := box12112_27_gram1077_leftRows.map Grid.ofRows
private theorem box12112_27_gram1077_left_eq : splitChild? row12112Orientation.signs box12112_27_gram1075_right 0 0 2 3 (98102843639953) false = box12112_27_gram1077_left := by decide +kernel

private def box12112_27_gram1077_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1075_right 0 0 2 3 (98102843639953) true).map Grid.toRows)
private def box12112_27_gram1077_right : Option (Grid 12) := box12112_27_gram1077_rightRows.map Grid.ofRows
private theorem box12112_27_gram1077_right_eq : splitChild? row12112Orientation.signs box12112_27_gram1075_right 0 0 2 3 (98102843639953) true = box12112_27_gram1077_right := by decide +kernel

private def box12112_27_gram1078_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1077_left.bind (run row12112Orientation.signs 7 0x6194643040314321431040212130))).map Grid.toRows)
private def box12112_27_gram1078_run0 : Option (Grid 12) := box12112_27_gram1078_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1078_run0_eq : (box12112_27_gram1077_left.bind (run row12112Orientation.signs 7 0x6194643040314321431040212130)) = box12112_27_gram1078_run0 := by decide +kernel

private theorem box12112_27_gram1078_run : box12112_27_gram1077_left.bind (run row12112Orientation.signs 7 0x6194643040314321431040212130) = box12112_27_gram1078_run0 :=
  box12112_27_gram1078_run0_eq

def box12112_27_gram1078 : Tree 12 := .close 7 0x6194643040314321431040212130
private theorem box12112_27_gram1078_checked : box12112_27_gram1078.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1077_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram1078_run (by decide +kernel)

private def box12112_27_gram1079_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1077_right.bind (run row12112Orientation.signs 7 0x6194643040314321431040212130))).map Grid.toRows)
private def box12112_27_gram1079_run0 : Option (Grid 12) := box12112_27_gram1079_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1079_run0_eq : (box12112_27_gram1077_right.bind (run row12112Orientation.signs 7 0x6194643040314321431040212130)) = box12112_27_gram1079_run0 := by decide +kernel

private theorem box12112_27_gram1079_run : box12112_27_gram1077_right.bind (run row12112Orientation.signs 7 0x6194643040314321431040212130) = box12112_27_gram1079_run0 :=
  box12112_27_gram1079_run0_eq

def box12112_27_gram1079 : Tree 12 := .close 7 0x6194643040314321431040212130
private theorem box12112_27_gram1079_checked : box12112_27_gram1079.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1077_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram1079_run (by decide +kernel)

def box12112_27_gram1077 : Tree 12 := .split 0 0x0 2 3 (98102843639953) box12112_27_gram1078 box12112_27_gram1079
private theorem box12112_27_gram1077_checked : box12112_27_gram1077.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1075_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram1077_run box12112_27_gram1077_left_eq box12112_27_gram1077_right_eq box12112_27_gram1078_checked box12112_27_gram1079_checked

def box12112_27_gram1075 : Tree 12 := .split 8 0x86909071867370639162906276326132 2 8 (-107299416468304) box12112_27_gram1076 box12112_27_gram1077
private theorem box12112_27_gram1075_checked : box12112_27_gram1075.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1074_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram1075_run box12112_27_gram1075_left_eq box12112_27_gram1075_right_eq box12112_27_gram1076_checked box12112_27_gram1077_checked

private def box12112_27_gram1080_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1074_right.bind (run row12112Orientation.signs 2 0x93626032))).map Grid.toRows)
private def box12112_27_gram1080_run0 : Option (Grid 12) := box12112_27_gram1080_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1080_run0_eq : (box12112_27_gram1074_right.bind (run row12112Orientation.signs 2 0x93626032)) = box12112_27_gram1080_run0 := by decide +kernel

private theorem box12112_27_gram1080_run : box12112_27_gram1074_right.bind (run row12112Orientation.signs 2 0x93626032) = box12112_27_gram1080_run0 :=
  box12112_27_gram1080_run0_eq

private def box12112_27_gram1080_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1080_run0 0 0 2 8 (-107299416468304) false).map Grid.toRows)
private def box12112_27_gram1080_left : Option (Grid 12) := box12112_27_gram1080_leftRows.map Grid.ofRows
private theorem box12112_27_gram1080_left_eq : splitChild? row12112Orientation.signs box12112_27_gram1080_run0 0 0 2 8 (-107299416468304) false = box12112_27_gram1080_left := by decide +kernel

private def box12112_27_gram1080_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1080_run0 0 0 2 8 (-107299416468304) true).map Grid.toRows)
private def box12112_27_gram1080_right : Option (Grid 12) := box12112_27_gram1080_rightRows.map Grid.ofRows
private theorem box12112_27_gram1080_right_eq : splitChild? row12112Orientation.signs box12112_27_gram1080_run0 0 0 2 8 (-107299416468304) true = box12112_27_gram1080_right := by decide +kernel

private def box12112_27_gram1081_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1080_left.bind (run row12112Orientation.signs 11 0x63216194643040634031432143914251918351828132))).map Grid.toRows)
private def box12112_27_gram1081_run0 : Option (Grid 12) := box12112_27_gram1081_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1081_run0_eq : (box12112_27_gram1080_left.bind (run row12112Orientation.signs 11 0x63216194643040634031432143914251918351828132)) = box12112_27_gram1081_run0 := by decide +kernel

private theorem box12112_27_gram1081_run : box12112_27_gram1080_left.bind (run row12112Orientation.signs 11 0x63216194643040634031432143914251918351828132) = box12112_27_gram1081_run0 :=
  box12112_27_gram1081_run0_eq

def box12112_27_gram1081 : Tree 12 := .close 11 0x63216194643040634031432143914251918351828132
private theorem box12112_27_gram1081_checked : box12112_27_gram1081.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1080_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram1081_run (by decide +kernel)

private theorem box12112_27_gram1082_run : box12112_27_gram1080_right.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram1080_right :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram1080_right

private def box12112_27_gram1082_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1080_right 0 0 2 3 (98102843639953) false).map Grid.toRows)
private def box12112_27_gram1082_left : Option (Grid 12) := box12112_27_gram1082_leftRows.map Grid.ofRows
private theorem box12112_27_gram1082_left_eq : splitChild? row12112Orientation.signs box12112_27_gram1080_right 0 0 2 3 (98102843639953) false = box12112_27_gram1082_left := by decide +kernel

private def box12112_27_gram1082_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1080_right 0 0 2 3 (98102843639953) true).map Grid.toRows)
private def box12112_27_gram1082_right : Option (Grid 12) := box12112_27_gram1082_rightRows.map Grid.ofRows
private theorem box12112_27_gram1082_right_eq : splitChild? row12112Orientation.signs box12112_27_gram1080_right 0 0 2 3 (98102843639953) true = box12112_27_gram1082_right := by decide +kernel

private def box12112_27_gram1083_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1082_left.bind (run row12112Orientation.signs 9 0x619464304031432143109162613240212130))).map Grid.toRows)
private def box12112_27_gram1083_run0 : Option (Grid 12) := box12112_27_gram1083_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1083_run0_eq : (box12112_27_gram1082_left.bind (run row12112Orientation.signs 9 0x619464304031432143109162613240212130)) = box12112_27_gram1083_run0 := by decide +kernel

private theorem box12112_27_gram1083_run : box12112_27_gram1082_left.bind (run row12112Orientation.signs 9 0x619464304031432143109162613240212130) = box12112_27_gram1083_run0 :=
  box12112_27_gram1083_run0_eq

def box12112_27_gram1083 : Tree 12 := .close 9 0x619464304031432143109162613240212130
private theorem box12112_27_gram1083_checked : box12112_27_gram1083.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1082_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram1083_run (by decide +kernel)

private def box12112_27_gram1084_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1082_right.bind (run row12112Orientation.signs 10 0x6194918381326132643040314321431040212130))).map Grid.toRows)
private def box12112_27_gram1084_run0 : Option (Grid 12) := box12112_27_gram1084_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1084_run0_eq : (box12112_27_gram1082_right.bind (run row12112Orientation.signs 10 0x6194918381326132643040314321431040212130)) = box12112_27_gram1084_run0 := by decide +kernel

private theorem box12112_27_gram1084_run : box12112_27_gram1082_right.bind (run row12112Orientation.signs 10 0x6194918381326132643040314321431040212130) = box12112_27_gram1084_run0 :=
  box12112_27_gram1084_run0_eq

def box12112_27_gram1084 : Tree 12 := .close 10 0x6194918381326132643040314321431040212130
private theorem box12112_27_gram1084_checked : box12112_27_gram1084.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1082_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram1084_run (by decide +kernel)

def box12112_27_gram1082 : Tree 12 := .split 0 0x0 2 3 (98102843639953) box12112_27_gram1083 box12112_27_gram1084
private theorem box12112_27_gram1082_checked : box12112_27_gram1082.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1080_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram1082_run box12112_27_gram1082_left_eq box12112_27_gram1082_right_eq box12112_27_gram1083_checked box12112_27_gram1084_checked

def box12112_27_gram1080 : Tree 12 := .split 2 0x93626032 2 8 (-107299416468304) box12112_27_gram1081 box12112_27_gram1082
private theorem box12112_27_gram1080_checked : box12112_27_gram1080.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1074_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram1080_run box12112_27_gram1080_left_eq box12112_27_gram1080_right_eq box12112_27_gram1081_checked box12112_27_gram1082_checked

def box12112_27_gram1074 : Tree 12 := .split 2 0x92717283 3 6 (55861298599161) box12112_27_gram1075 box12112_27_gram1080
private theorem box12112_27_gram1074_checked : box12112_27_gram1074.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1073_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram1074_run box12112_27_gram1074_left_eq box12112_27_gram1074_right_eq box12112_27_gram1075_checked box12112_27_gram1080_checked

private theorem box12112_27_gram1085_run : box12112_27_gram1073_right.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram1073_right :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram1073_right

private def box12112_27_gram1085_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1073_right 0 0 3 6 (55861298599161) false).map Grid.toRows)
private def box12112_27_gram1085_left : Option (Grid 12) := box12112_27_gram1085_leftRows.map Grid.ofRows
private theorem box12112_27_gram1085_left_eq : splitChild? row12112Orientation.signs box12112_27_gram1073_right 0 0 3 6 (55861298599161) false = box12112_27_gram1085_left := by decide +kernel

private def box12112_27_gram1085_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1073_right 0 0 3 6 (55861298599161) true).map Grid.toRows)
private def box12112_27_gram1085_right : Option (Grid 12) := box12112_27_gram1085_rightRows.map Grid.ofRows
private theorem box12112_27_gram1085_right_eq : splitChild? row12112Orientation.signs box12112_27_gram1073_right 0 0 3 6 (55861298599161) true = box12112_27_gram1085_right := by decide +kernel

private theorem box12112_27_gram1086_run : box12112_27_gram1085_left.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram1085_left :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram1085_left

private def box12112_27_gram1086_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1085_left 0 0 2 8 (-84708178831133) false).map Grid.toRows)
private def box12112_27_gram1086_left : Option (Grid 12) := box12112_27_gram1086_leftRows.map Grid.ofRows
private theorem box12112_27_gram1086_left_eq : splitChild? row12112Orientation.signs box12112_27_gram1085_left 0 0 2 8 (-84708178831133) false = box12112_27_gram1086_left := by decide +kernel

private def box12112_27_gram1086_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1085_left 0 0 2 8 (-84708178831133) true).map Grid.toRows)
private def box12112_27_gram1086_right : Option (Grid 12) := box12112_27_gram1086_rightRows.map Grid.ofRows
private theorem box12112_27_gram1086_right_eq : splitChild? row12112Orientation.signs box12112_27_gram1085_left 0 0 2 8 (-84708178831133) true = box12112_27_gram1086_right := by decide +kernel

private theorem box12112_27_gram1087_run : box12112_27_gram1086_left.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram1086_left :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram1086_left

private def box12112_27_gram1087_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1086_left 0 0 2 3 (98102843639953) false).map Grid.toRows)
private def box12112_27_gram1087_left : Option (Grid 12) := box12112_27_gram1087_leftRows.map Grid.ofRows
private theorem box12112_27_gram1087_left_eq : splitChild? row12112Orientation.signs box12112_27_gram1086_left 0 0 2 3 (98102843639953) false = box12112_27_gram1087_left := by decide +kernel

private def box12112_27_gram1087_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1086_left 0 0 2 3 (98102843639953) true).map Grid.toRows)
private def box12112_27_gram1087_right : Option (Grid 12) := box12112_27_gram1087_rightRows.map Grid.ofRows
private theorem box12112_27_gram1087_right_eq : splitChild? row12112Orientation.signs box12112_27_gram1086_left 0 0 2 3 (98102843639953) true = box12112_27_gram1087_right := by decide +kernel

private def box12112_27_gram1088_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1087_left.bind (run row12112Orientation.signs 12 0x619464818431862143214310916286528132613240212130))).map Grid.toRows)
private def box12112_27_gram1088_run0 : Option (Grid 12) := box12112_27_gram1088_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1088_run0_eq : (box12112_27_gram1087_left.bind (run row12112Orientation.signs 12 0x619464818431862143214310916286528132613240212130)) = box12112_27_gram1088_run0 := by decide +kernel

private theorem box12112_27_gram1088_run : box12112_27_gram1087_left.bind (run row12112Orientation.signs 12 0x619464818431862143214310916286528132613240212130) = box12112_27_gram1088_run0 :=
  box12112_27_gram1088_run0_eq

def box12112_27_gram1088 : Tree 12 := .close 12 0x619464818431862143214310916286528132613240212130
private theorem box12112_27_gram1088_checked : box12112_27_gram1088.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1087_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram1088_run (by decide +kernel)

private def box12112_27_gram1089_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1087_right.bind (run row12112Orientation.signs 11 0x61949162613264302130321040314321431040212130))).map Grid.toRows)
private def box12112_27_gram1089_run0 : Option (Grid 12) := box12112_27_gram1089_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1089_run0_eq : (box12112_27_gram1087_right.bind (run row12112Orientation.signs 11 0x61949162613264302130321040314321431040212130)) = box12112_27_gram1089_run0 := by decide +kernel

private theorem box12112_27_gram1089_run : box12112_27_gram1087_right.bind (run row12112Orientation.signs 11 0x61949162613264302130321040314321431040212130) = box12112_27_gram1089_run0 :=
  box12112_27_gram1089_run0_eq

def box12112_27_gram1089 : Tree 12 := .close 11 0x61949162613264302130321040314321431040212130
private theorem box12112_27_gram1089_checked : box12112_27_gram1089.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1087_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram1089_run (by decide +kernel)

def box12112_27_gram1087 : Tree 12 := .split 0 0x0 2 3 (98102843639953) box12112_27_gram1088 box12112_27_gram1089
private theorem box12112_27_gram1087_checked : box12112_27_gram1087.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1086_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram1087_run box12112_27_gram1087_left_eq box12112_27_gram1087_right_eq box12112_27_gram1088_checked box12112_27_gram1089_checked

private def box12112_27_gram1090_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1086_right.bind (run row12112Orientation.signs 21 0x214343626432428142518431432143105496958681636582618286324021862042855182865281328032))).map Grid.toRows)
private def box12112_27_gram1090_run0 : Option (Grid 12) := box12112_27_gram1090_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1090_run0_eq : (box12112_27_gram1086_right.bind (run row12112Orientation.signs 21 0x214343626432428142518431432143105496958681636582618286324021862042855182865281328032)) = box12112_27_gram1090_run0 := by decide +kernel

private theorem box12112_27_gram1090_run : box12112_27_gram1086_right.bind (run row12112Orientation.signs 21 0x214343626432428142518431432143105496958681636582618286324021862042855182865281328032) = box12112_27_gram1090_run0 :=
  box12112_27_gram1090_run0_eq

def box12112_27_gram1090 : Tree 12 := .close 21 0x214343626432428142518431432143105496958681636582618286324021862042855182865281328032
private theorem box12112_27_gram1090_checked : box12112_27_gram1090.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1086_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram1090_run (by decide +kernel)

def box12112_27_gram1086 : Tree 12 := .split 0 0x0 2 8 (-84708178831133) box12112_27_gram1087 box12112_27_gram1090
private theorem box12112_27_gram1086_checked : box12112_27_gram1086.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1085_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram1086_run box12112_27_gram1086_left_eq box12112_27_gram1086_right_eq box12112_27_gram1087_checked box12112_27_gram1090_checked

private def box12112_27_gram1091_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1085_right.bind (run row12112Orientation.signs 3 0x726370637683))).map Grid.toRows)
private def box12112_27_gram1091_run0 : Option (Grid 12) := box12112_27_gram1091_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1091_run0_eq : (box12112_27_gram1085_right.bind (run row12112Orientation.signs 3 0x726370637683)) = box12112_27_gram1091_run0 := by decide +kernel

private theorem box12112_27_gram1091_run : box12112_27_gram1085_right.bind (run row12112Orientation.signs 3 0x726370637683) = box12112_27_gram1091_run0 :=
  box12112_27_gram1091_run0_eq

private def box12112_27_gram1091_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1091_run0 0 0 2 8 (-84708178831133) false).map Grid.toRows)
private def box12112_27_gram1091_left : Option (Grid 12) := box12112_27_gram1091_leftRows.map Grid.ofRows
private theorem box12112_27_gram1091_left_eq : splitChild? row12112Orientation.signs box12112_27_gram1091_run0 0 0 2 8 (-84708178831133) false = box12112_27_gram1091_left := by decide +kernel

private def box12112_27_gram1091_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1091_run0 0 0 2 8 (-84708178831133) true).map Grid.toRows)
private def box12112_27_gram1091_right : Option (Grid 12) := box12112_27_gram1091_rightRows.map Grid.ofRows
private theorem box12112_27_gram1091_right_eq : splitChild? row12112Orientation.signs box12112_27_gram1091_run0 0 0 2 8 (-84708178831133) true = box12112_27_gram1091_right := by decide +kernel

private theorem box12112_27_gram1092_run : box12112_27_gram1091_left.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram1091_left :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram1091_left

private def box12112_27_gram1092_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1091_left 0 0 2 3 (98102843639953) false).map Grid.toRows)
private def box12112_27_gram1092_left : Option (Grid 12) := box12112_27_gram1092_leftRows.map Grid.ofRows
private theorem box12112_27_gram1092_left_eq : splitChild? row12112Orientation.signs box12112_27_gram1091_left 0 0 2 3 (98102843639953) false = box12112_27_gram1092_left := by decide +kernel

private def box12112_27_gram1092_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1091_left 0 0 2 3 (98102843639953) true).map Grid.toRows)
private def box12112_27_gram1092_right : Option (Grid 12) := box12112_27_gram1092_rightRows.map Grid.ofRows
private theorem box12112_27_gram1092_right_eq : splitChild? row12112Orientation.signs box12112_27_gram1091_left 0 0 2 3 (98102843639953) true = box12112_27_gram1092_right := by decide +kernel

private def box12112_27_gram1093_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1092_left.bind (run row12112Orientation.signs 12 0x619464818431862143214310916286528132613240212130))).map Grid.toRows)
private def box12112_27_gram1093_run0 : Option (Grid 12) := box12112_27_gram1093_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1093_run0_eq : (box12112_27_gram1092_left.bind (run row12112Orientation.signs 12 0x619464818431862143214310916286528132613240212130)) = box12112_27_gram1093_run0 := by decide +kernel

private theorem box12112_27_gram1093_run : box12112_27_gram1092_left.bind (run row12112Orientation.signs 12 0x619464818431862143214310916286528132613240212130) = box12112_27_gram1093_run0 :=
  box12112_27_gram1093_run0_eq

def box12112_27_gram1093 : Tree 12 := .close 12 0x619464818431862143214310916286528132613240212130
private theorem box12112_27_gram1093_checked : box12112_27_gram1093.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1092_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram1093_run (by decide +kernel)

private def box12112_27_gram1094_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1092_right.bind (run row12112Orientation.signs 9 0x619491626132643040314321431040212130))).map Grid.toRows)
private def box12112_27_gram1094_run0 : Option (Grid 12) := box12112_27_gram1094_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1094_run0_eq : (box12112_27_gram1092_right.bind (run row12112Orientation.signs 9 0x619491626132643040314321431040212130)) = box12112_27_gram1094_run0 := by decide +kernel

private theorem box12112_27_gram1094_run : box12112_27_gram1092_right.bind (run row12112Orientation.signs 9 0x619491626132643040314321431040212130) = box12112_27_gram1094_run0 :=
  box12112_27_gram1094_run0_eq

def box12112_27_gram1094 : Tree 12 := .close 9 0x619491626132643040314321431040212130
private theorem box12112_27_gram1094_checked : box12112_27_gram1094.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1092_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram1094_run (by decide +kernel)

def box12112_27_gram1092 : Tree 12 := .split 0 0x0 2 3 (98102843639953) box12112_27_gram1093 box12112_27_gram1094
private theorem box12112_27_gram1092_checked : box12112_27_gram1092.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1091_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram1092_run box12112_27_gram1092_left_eq box12112_27_gram1092_right_eq box12112_27_gram1093_checked box12112_27_gram1094_checked

private def box12112_27_gram1095_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1091_right.bind (run row12112Orientation.signs 14 0x84628452428184717421742042857283718381636182865281327280))).map Grid.toRows)
private def box12112_27_gram1095_run0 : Option (Grid 12) := box12112_27_gram1095_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1095_run0_eq : (box12112_27_gram1091_right.bind (run row12112Orientation.signs 14 0x84628452428184717421742042857283718381636182865281327280)) = box12112_27_gram1095_run0 := by decide +kernel

private theorem box12112_27_gram1095_run : box12112_27_gram1091_right.bind (run row12112Orientation.signs 14 0x84628452428184717421742042857283718381636182865281327280) = box12112_27_gram1095_run0 :=
  box12112_27_gram1095_run0_eq

def box12112_27_gram1095 : Tree 12 := .close 14 0x84628452428184717421742042857283718381636182865281327280
private theorem box12112_27_gram1095_checked : box12112_27_gram1095.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1091_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram1095_run (by decide +kernel)

def box12112_27_gram1091 : Tree 12 := .split 3 0x726370637683 2 8 (-84708178831133) box12112_27_gram1092 box12112_27_gram1095
private theorem box12112_27_gram1091_checked : box12112_27_gram1091.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1085_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram1091_run box12112_27_gram1091_left_eq box12112_27_gram1091_right_eq box12112_27_gram1092_checked box12112_27_gram1095_checked

def box12112_27_gram1085 : Tree 12 := .split 0 0x0 3 6 (55861298599161) box12112_27_gram1086 box12112_27_gram1091
private theorem box12112_27_gram1085_checked : box12112_27_gram1085.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1073_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram1085_run box12112_27_gram1085_left_eq box12112_27_gram1085_right_eq box12112_27_gram1086_checked box12112_27_gram1091_checked

def box12112_27_gram1073 : Tree 12 := .split 10 0x4251916393625132927151205062653261326032 2 8 (-96003797649718) box12112_27_gram1074 box12112_27_gram1085
private theorem box12112_27_gram1073_checked : box12112_27_gram1073.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1049_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram1073_run box12112_27_gram1073_left_eq box12112_27_gram1073_right_eq box12112_27_gram1074_checked box12112_27_gram1085_checked

def box12112_27_gram1049 : Tree 12 := .split 1 0x7283 3 6 (44084476504053) box12112_27_gram1050 box12112_27_gram1073
private theorem box12112_27_gram1049_checked : box12112_27_gram1049.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1048_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram1049_run box12112_27_gram1049_left_eq box12112_27_gram1049_right_eq box12112_27_gram1050_checked box12112_27_gram1073_checked

private def box12112_27_gram1096_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1048_right.bind (run row12112Orientation.signs 8 0x80418431403184214321402142858132))).map Grid.toRows)
private def box12112_27_gram1096_run0 : Option (Grid 12) := box12112_27_gram1096_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1096_run0_eq : (box12112_27_gram1048_right.bind (run row12112Orientation.signs 8 0x80418431403184214321402142858132)) = box12112_27_gram1096_run0 := by decide +kernel

private theorem box12112_27_gram1096_run : box12112_27_gram1048_right.bind (run row12112Orientation.signs 8 0x80418431403184214321402142858132) = box12112_27_gram1096_run0 :=
  box12112_27_gram1096_run0_eq

def box12112_27_gram1096 : Tree 12 := .close 8 0x80418431403184214321402142858132
private theorem box12112_27_gram1096_checked : box12112_27_gram1096.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1048_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram1096_run (by decide +kernel)

def box12112_27_gram1048 : Tree 12 := .split 0 0x0 2 8 (-73412560012547) box12112_27_gram1049 box12112_27_gram1096
private theorem box12112_27_gram1048_checked : box12112_27_gram1048.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1047_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram1048_run box12112_27_gram1048_left_eq box12112_27_gram1048_right_eq box12112_27_gram1049_checked box12112_27_gram1096_checked

private def box12112_27_gram1097_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1047_right.bind (run row12112Orientation.signs 3 0x768386736132))).map Grid.toRows)
private def box12112_27_gram1097_run0 : Option (Grid 12) := box12112_27_gram1097_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1097_run0_eq : (box12112_27_gram1047_right.bind (run row12112Orientation.signs 3 0x768386736132)) = box12112_27_gram1097_run0 := by decide +kernel

private theorem box12112_27_gram1097_run : box12112_27_gram1047_right.bind (run row12112Orientation.signs 3 0x768386736132) = box12112_27_gram1097_run0 :=
  box12112_27_gram1097_run0_eq

private def box12112_27_gram1097_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1097_run0 0 0 2 8 (-73412560012547) false).map Grid.toRows)
private def box12112_27_gram1097_left : Option (Grid 12) := box12112_27_gram1097_leftRows.map Grid.ofRows
private theorem box12112_27_gram1097_left_eq : splitChild? row12112Orientation.signs box12112_27_gram1097_run0 0 0 2 8 (-73412560012547) false = box12112_27_gram1097_left := by decide +kernel

private def box12112_27_gram1097_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1097_run0 0 0 2 8 (-73412560012547) true).map Grid.toRows)
private def box12112_27_gram1097_right : Option (Grid 12) := box12112_27_gram1097_rightRows.map Grid.ofRows
private theorem box12112_27_gram1097_right_eq : splitChild? row12112Orientation.signs box12112_27_gram1097_run0 0 0 2 8 (-73412560012547) true = box12112_27_gram1097_right := by decide +kernel

private def box12112_27_gram1098_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1097_left.bind (run row12112Orientation.signs 3 0x927172836582))).map Grid.toRows)
private def box12112_27_gram1098_run0 : Option (Grid 12) := box12112_27_gram1098_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1098_run0_eq : (box12112_27_gram1097_left.bind (run row12112Orientation.signs 3 0x927172836582)) = box12112_27_gram1098_run0 := by decide +kernel

private theorem box12112_27_gram1098_run : box12112_27_gram1097_left.bind (run row12112Orientation.signs 3 0x927172836582) = box12112_27_gram1098_run0 :=
  box12112_27_gram1098_run0_eq

private def box12112_27_gram1098_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1098_run0 0 0 3 6 (91191764884487) false).map Grid.toRows)
private def box12112_27_gram1098_left : Option (Grid 12) := box12112_27_gram1098_leftRows.map Grid.ofRows
private theorem box12112_27_gram1098_left_eq : splitChild? row12112Orientation.signs box12112_27_gram1098_run0 0 0 3 6 (91191764884487) false = box12112_27_gram1098_left := by decide +kernel

private def box12112_27_gram1098_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1098_run0 0 0 3 6 (91191764884487) true).map Grid.toRows)
private def box12112_27_gram1098_right : Option (Grid 12) := box12112_27_gram1098_rightRows.map Grid.ofRows
private theorem box12112_27_gram1098_right_eq : splitChild? row12112Orientation.signs box12112_27_gram1098_run0 0 0 3 6 (91191764884487) true = box12112_27_gram1098_right := by decide +kernel

private def box12112_27_gram1099_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1098_left.bind (run row12112Orientation.signs 19 0x421040314391936291629271425172635132b120512076839163b06350639362653261326032))).map Grid.toRows)
private def box12112_27_gram1099_run0 : Option (Grid 12) := box12112_27_gram1099_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1099_run0_eq : (box12112_27_gram1098_left.bind (run row12112Orientation.signs 19 0x421040314391936291629271425172635132b120512076839163b06350639362653261326032)) = box12112_27_gram1099_run0 := by decide +kernel

private theorem box12112_27_gram1099_run : box12112_27_gram1098_left.bind (run row12112Orientation.signs 19 0x421040314391936291629271425172635132b120512076839163b06350639362653261326032) = box12112_27_gram1099_run0 :=
  box12112_27_gram1099_run0_eq

private def box12112_27_gram1099_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1099_run0 0 0 2 8 (-96003797649718) false).map Grid.toRows)
private def box12112_27_gram1099_left : Option (Grid 12) := box12112_27_gram1099_leftRows.map Grid.ofRows
private theorem box12112_27_gram1099_left_eq : splitChild? row12112Orientation.signs box12112_27_gram1099_run0 0 0 2 8 (-96003797649718) false = box12112_27_gram1099_left := by decide +kernel

private def box12112_27_gram1099_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1099_run0 0 0 2 8 (-96003797649718) true).map Grid.toRows)
private def box12112_27_gram1099_right : Option (Grid 12) := box12112_27_gram1099_rightRows.map Grid.ofRows
private theorem box12112_27_gram1099_right_eq : splitChild? row12112Orientation.signs box12112_27_gram1099_run0 0 0 2 8 (-96003797649718) true = box12112_27_gram1099_right := by decide +kernel

private theorem box12112_27_gram1100_run : box12112_27_gram1099_left.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram1099_left :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram1099_left

private def box12112_27_gram1100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1099_left 0 0 3 6 (79414942789378) false).map Grid.toRows)
private def box12112_27_gram1100_left : Option (Grid 12) := box12112_27_gram1100_leftRows.map Grid.ofRows
private theorem box12112_27_gram1100_left_eq : splitChild? row12112Orientation.signs box12112_27_gram1099_left 0 0 3 6 (79414942789378) false = box12112_27_gram1100_left := by decide +kernel

private def box12112_27_gram1100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1099_left 0 0 3 6 (79414942789378) true).map Grid.toRows)
private def box12112_27_gram1100_right : Option (Grid 12) := box12112_27_gram1100_rightRows.map Grid.ofRows
private theorem box12112_27_gram1100_right_eq : splitChild? row12112Orientation.signs box12112_27_gram1099_left 0 0 3 6 (79414942789378) true = box12112_27_gram1100_right := by decide +kernel

private def box12112_27_gram1101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1100_left.bind (run row12112Orientation.signs 21 0x603163216194643242614321643042306194426340314321643042304031432143919362916261326032))).map Grid.toRows)
private def box12112_27_gram1101_run0 : Option (Grid 12) := box12112_27_gram1101_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1101_run0_eq : (box12112_27_gram1100_left.bind (run row12112Orientation.signs 21 0x603163216194643242614321643042306194426340314321643042304031432143919362916261326032)) = box12112_27_gram1101_run0 := by decide +kernel

private theorem box12112_27_gram1101_run : box12112_27_gram1100_left.bind (run row12112Orientation.signs 21 0x603163216194643242614321643042306194426340314321643042304031432143919362916261326032) = box12112_27_gram1101_run0 :=
  box12112_27_gram1101_run0_eq

def box12112_27_gram1101 : Tree 12 := .close 21 0x603163216194643242614321643042306194426340314321643042304031432143919362916261326032
private theorem box12112_27_gram1101_checked : box12112_27_gram1101.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1100_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram1101_run (by decide +kernel)

private def box12112_27_gram1102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1100_right.bind (run row12112Orientation.signs 32 0x10b661949174b074b463b06370634063764374b2b372b172b342b142b4326432b26142614031742143214230b1a4a1946194916474834263b172a142b43240314321643042304296b263406340314321643042307285403175214321b387b86372634391b3877683b86393626032))).map Grid.toRows)
private def box12112_27_gram1102_run0 : Option (Grid 12) := box12112_27_gram1102_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1102_run0_eq : (box12112_27_gram1100_right.bind (run row12112Orientation.signs 32 0x10b661949174b074b463b06370634063764374b2b372b172b342b142b4326432b26142614031742143214230b1a4a1946194916474834263b172a142b43240314321643042304296b263406340314321643042307285403175214321b387b86372634391b3877683b86393626032)) = box12112_27_gram1102_run0 := by decide +kernel

private def box12112_27_gram1102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1102_run0.bind (run row12112Orientation.signs 23 0x10b661949174b074b463b06370634063764374b2b372b172b342b142b4326432b26142614031742143214230b1a4))).map Grid.toRows)
private def box12112_27_gram1102_run32 : Option (Grid 12) := box12112_27_gram1102_run32Rows.map Grid.ofRows
private theorem box12112_27_gram1102_run32_eq : (box12112_27_gram1102_run0.bind (run row12112Orientation.signs 23 0x10b661949174b074b463b06370634063764374b2b372b172b342b142b4326432b26142614031742143214230b1a4)) = box12112_27_gram1102_run32 := by decide +kernel

private theorem box12112_27_gram1102_run : box12112_27_gram1100_right.bind (run row12112Orientation.signs 55 0x10b661949174b074b463b06370634063764374b2b372b172b342b142b4326432b26142614031742143214230b1a4a1946194916474834263b172a142b43240314321643042304296b263406340314321643042307285403175214321b387b86372634391b3877683b86393626032) = box12112_27_gram1102_run32 :=
  run_from_eq row12112Orientation.signs 32 23 0x10b661949174b074b463b06370634063764374b2b372b172b342b142b4326432b26142614031742143214230b1a4a1946194916474834263b172a142b43240314321643042304296b263406340314321643042307285403175214321b387b86372634391b3877683b86393626032 box12112_27_gram1102_run0_eq (box12112_27_gram1102_run32_eq)

def box12112_27_gram1102 : Tree 12 := .close 55 0x10b661949174b074b463b06370634063764374b2b372b172b342b142b4326432b26142614031742143214230b1a4a1946194916474834263b172a142b43240314321643042304296b263406340314321643042307285403175214321b387b86372634391b3877683b86393626032
private theorem box12112_27_gram1102_checked : box12112_27_gram1102.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1100_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram1102_run (by decide +kernel)

def box12112_27_gram1100 : Tree 12 := .split 0 0x0 3 6 (79414942789378) box12112_27_gram1101 box12112_27_gram1102
private theorem box12112_27_gram1100_checked : box12112_27_gram1100.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1099_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram1100_run box12112_27_gram1100_left_eq box12112_27_gram1100_right_eq box12112_27_gram1101_checked box12112_27_gram1102_checked

private def box12112_27_gram1103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1099_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_27_gram1103_run0 : Option (Grid 12) := box12112_27_gram1103_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1103_run0_eq : (box12112_27_gram1099_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_27_gram1103_run0 := by decide +kernel

private theorem box12112_27_gram1103_run : box12112_27_gram1099_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_27_gram1103_run0 :=
  box12112_27_gram1103_run0_eq

private def box12112_27_gram1103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1103_run0 0 0 3 6 (79414942789378) false).map Grid.toRows)
private def box12112_27_gram1103_left : Option (Grid 12) := box12112_27_gram1103_leftRows.map Grid.ofRows
private theorem box12112_27_gram1103_left_eq : splitChild? row12112Orientation.signs box12112_27_gram1103_run0 0 0 3 6 (79414942789378) false = box12112_27_gram1103_left := by decide +kernel

private def box12112_27_gram1103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram1103_run0 0 0 3 6 (79414942789378) true).map Grid.toRows)
private def box12112_27_gram1103_right : Option (Grid 12) := box12112_27_gram1103_rightRows.map Grid.ofRows
private theorem box12112_27_gram1103_right_eq : splitChild? row12112Orientation.signs box12112_27_gram1103_run0 0 0 3 6 (79414942789378) true = box12112_27_gram1103_right := by decide +kernel

private def box12112_27_gram1104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1103_left.bind (run row12112Orientation.signs 32 0x61b771b6b16476b3b463b163b372b342b4326432b2614261762143214230b1a4a194619491644263b172a142b432a2414031432164304230b2634063403143217280b387726370634391b860a1947683b063936261326032))).map Grid.toRows)
private def box12112_27_gram1104_run0 : Option (Grid 12) := box12112_27_gram1104_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1104_run0_eq : (box12112_27_gram1103_left.bind (run row12112Orientation.signs 32 0x61b771b6b16476b3b463b163b372b342b4326432b2614261762143214230b1a4a194619491644263b172a142b432a2414031432164304230b2634063403143217280b387726370634391b860a1947683b063936261326032)) = box12112_27_gram1104_run0 := by decide +kernel

private def box12112_27_gram1104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1104_run0.bind (run row12112Orientation.signs 12 0x61b771b6b16476b3b463b163b372b342b4326432b2614261))).map Grid.toRows)
private def box12112_27_gram1104_run32 : Option (Grid 12) := box12112_27_gram1104_run32Rows.map Grid.ofRows
private theorem box12112_27_gram1104_run32_eq : (box12112_27_gram1104_run0.bind (run row12112Orientation.signs 12 0x61b771b6b16476b3b463b163b372b342b4326432b2614261)) = box12112_27_gram1104_run32 := by decide +kernel

private theorem box12112_27_gram1104_run : box12112_27_gram1103_left.bind (run row12112Orientation.signs 44 0x61b771b6b16476b3b463b163b372b342b4326432b2614261762143214230b1a4a194619491644263b172a142b432a2414031432164304230b2634063403143217280b387726370634391b860a1947683b063936261326032) = box12112_27_gram1104_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0x61b771b6b16476b3b463b163b372b342b4326432b2614261762143214230b1a4a194619491644263b172a142b432a2414031432164304230b2634063403143217280b387726370634391b860a1947683b063936261326032 box12112_27_gram1104_run0_eq (box12112_27_gram1104_run32_eq)

def box12112_27_gram1104 : Tree 12 := .close 44 0x61b771b6b16476b3b463b163b372b342b4326432b2614261762143214230b1a4a194619491644263b172a142b432a2414031432164304230b2634063403143217280b387726370634391b860a1947683b063936261326032
private theorem box12112_27_gram1104_checked : box12112_27_gram1104.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1103_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram1104_run (by decide +kernel)

private def box12112_27_gram1105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1103_right.bind (run row12112Orientation.signs 32 0xb172b142b241b4214230b1a4a1949164b463b2634263b372b172b342a142b4324031432164304230b2634263b3724031432164304230b263b372403143217280b263726370634391b3877683b8639362))).map Grid.toRows)
private def box12112_27_gram1105_run0 : Option (Grid 12) := box12112_27_gram1105_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1105_run0_eq : (box12112_27_gram1103_right.bind (run row12112Orientation.signs 32 0xb172b142b241b4214230b1a4a1949164b463b2634263b372b172b342a142b4324031432164304230b2634263b3724031432164304230b263b372403143217280b263726370634391b3877683b8639362)) = box12112_27_gram1105_run0 := by decide +kernel

private def box12112_27_gram1105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1105_run0.bind (run row12112Orientation.signs 8 0xb172b142b241b4214230b1a4a1949164))).map Grid.toRows)
private def box12112_27_gram1105_run32 : Option (Grid 12) := box12112_27_gram1105_run32Rows.map Grid.ofRows
private theorem box12112_27_gram1105_run32_eq : (box12112_27_gram1105_run0.bind (run row12112Orientation.signs 8 0xb172b142b241b4214230b1a4a1949164)) = box12112_27_gram1105_run32 := by decide +kernel

private theorem box12112_27_gram1105_run : box12112_27_gram1103_right.bind (run row12112Orientation.signs 40 0xb172b142b241b4214230b1a4a1949164b463b2634263b372b172b342a142b4324031432164304230b2634263b3724031432164304230b263b372403143217280b263726370634391b3877683b8639362) = box12112_27_gram1105_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0xb172b142b241b4214230b1a4a1949164b463b2634263b372b172b342a142b4324031432164304230b2634263b3724031432164304230b263b372403143217280b263726370634391b3877683b8639362 box12112_27_gram1105_run0_eq (box12112_27_gram1105_run32_eq)

def box12112_27_gram1105 : Tree 12 := .close 40 0xb172b142b241b4214230b1a4a1949164b463b2634263b372b172b342a142b4324031432164304230b2634263b3724031432164304230b263b372403143217280b263726370634391b3877683b8639362
private theorem box12112_27_gram1105_checked : box12112_27_gram1105.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1103_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram1105_run (by decide +kernel)

def box12112_27_gram1103 : Tree 12 := .split 1 0x4285 3 6 (79414942789378) box12112_27_gram1104 box12112_27_gram1105
private theorem box12112_27_gram1103_checked : box12112_27_gram1103.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1099_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram1103_run box12112_27_gram1103_left_eq box12112_27_gram1103_right_eq box12112_27_gram1104_checked box12112_27_gram1105_checked

def box12112_27_gram1099 : Tree 12 := .split 19 0x421040314391936291629271425172635132b120512076839163b06350639362653261326032 2 8 (-96003797649718) box12112_27_gram1100 box12112_27_gram1103
private theorem box12112_27_gram1099_checked : box12112_27_gram1099.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1098_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram1099_run box12112_27_gram1099_left_eq box12112_27_gram1099_right_eq box12112_27_gram1100_checked box12112_27_gram1103_checked

private def box12112_27_gram1106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1098_right.bind (run row12112Orientation.signs 32 0x54b3b5835483b8738473b56374b2b36272b1b271b26143214230b387429661947483b87371b2b172b342b1426432b2614031b42143214230b3874296b1a46194b873b172b342a1426432b2614031b421432142304296b1a4b172a142b4326432403143214230b3874296b863b2636432403143214230b387b863403143214210b387439142514031a194b863726393629162513243919271b1205120b3877683b8637263b063506393629162653261326032))).map Grid.toRows)
private def box12112_27_gram1106_run0 : Option (Grid 12) := box12112_27_gram1106_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1106_run0_eq : (box12112_27_gram1098_right.bind (run row12112Orientation.signs 32 0x54b3b5835483b8738473b56374b2b36272b1b271b26143214230b387429661947483b87371b2b172b342b1426432b2614031b42143214230b3874296b1a46194b873b172b342a1426432b2614031b421432142304296b1a4b172a142b4326432403143214230b3874296b863b2636432403143214230b387b863403143214210b387439142514031a194b863726393629162513243919271b1205120b3877683b8637263b063506393629162653261326032)) = box12112_27_gram1106_run0 := by decide +kernel

private def box12112_27_gram1106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1106_run0.bind (run row12112Orientation.signs 32 0x54b3b5835483b8738473b56374b2b36272b1b271b26143214230b387429661947483b87371b2b172b342b1426432b2614031b42143214230b3874296b1a46194b873b172b342a1426432b2614031b421432142304296b1a4b172a142b4326432403143214230b3874296b863b26364324031))).map Grid.toRows)
private def box12112_27_gram1106_run32 : Option (Grid 12) := box12112_27_gram1106_run32Rows.map Grid.ofRows
private theorem box12112_27_gram1106_run32_eq : (box12112_27_gram1106_run0.bind (run row12112Orientation.signs 32 0x54b3b5835483b8738473b56374b2b36272b1b271b26143214230b387429661947483b87371b2b172b342b1426432b2614031b42143214230b3874296b1a46194b873b172b342a1426432b2614031b421432142304296b1a4b172a142b4326432403143214230b3874296b863b26364324031)) = box12112_27_gram1106_run32 := by decide +kernel

private def box12112_27_gram1106_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1106_run32.bind (run row12112Orientation.signs 25 0x54b3b5835483b8738473b56374b2b36272b1b271b26143214230b387429661947483b87371b2b172b342b1426432b2614031))).map Grid.toRows)
private def box12112_27_gram1106_run64 : Option (Grid 12) := box12112_27_gram1106_run64Rows.map Grid.ofRows
private theorem box12112_27_gram1106_run64_eq : (box12112_27_gram1106_run32.bind (run row12112Orientation.signs 25 0x54b3b5835483b8738473b56374b2b36272b1b271b26143214230b387429661947483b87371b2b172b342b1426432b2614031)) = box12112_27_gram1106_run64 := by decide +kernel

private theorem box12112_27_gram1106_run : box12112_27_gram1098_right.bind (run row12112Orientation.signs 89 0x54b3b5835483b8738473b56374b2b36272b1b271b26143214230b387429661947483b87371b2b172b342b1426432b2614031b42143214230b3874296b1a46194b873b172b342a1426432b2614031b421432142304296b1a4b172a142b4326432403143214230b3874296b863b2636432403143214230b387b863403143214210b387439142514031a194b863726393629162513243919271b1205120b3877683b8637263b063506393629162653261326032) = box12112_27_gram1106_run64 :=
  run_from_eq row12112Orientation.signs 32 57 0x54b3b5835483b8738473b56374b2b36272b1b271b26143214230b387429661947483b87371b2b172b342b1426432b2614031b42143214230b3874296b1a46194b873b172b342a1426432b2614031b421432142304296b1a4b172a142b4326432403143214230b3874296b863b2636432403143214230b387b863403143214210b387439142514031a194b863726393629162513243919271b1205120b3877683b8637263b063506393629162653261326032 box12112_27_gram1106_run0_eq (run_from_eq row12112Orientation.signs 32 25 0x54b3b5835483b8738473b56374b2b36272b1b271b26143214230b387429661947483b87371b2b172b342b1426432b2614031b42143214230b3874296b1a46194b873b172b342a1426432b2614031b421432142304296b1a4b172a142b4326432403143214230b3874296b863b26364324031 box12112_27_gram1106_run32_eq (box12112_27_gram1106_run64_eq))

def box12112_27_gram1106 : Tree 12 := .close 89 0x54b3b5835483b8738473b56374b2b36272b1b271b26143214230b387429661947483b87371b2b172b342b1426432b2614031b42143214230b3874296b1a46194b873b172b342a1426432b2614031b421432142304296b1a4b172a142b4326432403143214230b3874296b863b2636432403143214230b387b863403143214210b387439142514031a194b863726393629162513243919271b1205120b3877683b8637263b063506393629162653261326032
private theorem box12112_27_gram1106_checked : box12112_27_gram1106.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1098_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram1106_run (by decide +kernel)

def box12112_27_gram1098 : Tree 12 := .split 3 0x927172836582 3 6 (91191764884487) box12112_27_gram1099 box12112_27_gram1106
private theorem box12112_27_gram1098_checked : box12112_27_gram1098.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1097_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram1098_run box12112_27_gram1098_left_eq box12112_27_gram1098_right_eq box12112_27_gram1099_checked box12112_27_gram1106_checked

private def box12112_27_gram1107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1097_right.bind (run row12112Orientation.signs 3 0x862181628132))).map Grid.toRows)
private def box12112_27_gram1107_run0 : Option (Grid 12) := box12112_27_gram1107_run0Rows.map Grid.ofRows
private theorem box12112_27_gram1107_run0_eq : (box12112_27_gram1097_right.bind (run row12112Orientation.signs 3 0x862181628132)) = box12112_27_gram1107_run0 := by decide +kernel

private theorem box12112_27_gram1107_run : box12112_27_gram1097_right.bind (run row12112Orientation.signs 3 0x862181628132) = box12112_27_gram1107_run0 :=
  box12112_27_gram1107_run0_eq

def box12112_27_gram1107 : Tree 12 := .close 3 0x862181628132
private theorem box12112_27_gram1107_checked : box12112_27_gram1107.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1097_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram1107_run (by decide +kernel)

def box12112_27_gram1097 : Tree 12 := .split 3 0x768386736132 2 8 (-73412560012547) box12112_27_gram1098 box12112_27_gram1107
private theorem box12112_27_gram1097_checked : box12112_27_gram1097.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1047_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram1097_run box12112_27_gram1097_left_eq box12112_27_gram1097_right_eq box12112_27_gram1098_checked box12112_27_gram1107_checked

def box12112_27_gram1047 : Tree 12 := .split 14 0x42103210213032102130321021303210613021303210603272302130 3 6 (67638120694270) box12112_27_gram1048 box12112_27_gram1097
theorem box12112_27_gram1047_checked : box12112_27_gram1047.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram921_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram1047_run box12112_27_gram1047_left_eq box12112_27_gram1047_right_eq box12112_27_gram1048_checked box12112_27_gram1097_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
