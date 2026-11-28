module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

/-! # Gram checks for row 27686 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_17_gram1045_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1044_left.bind (run row27686Orientation.signs 9 0x43714351a941974191735073a47154717031))).map Grid.toRows)
private def box27686_17_gram1045_run0 : Option (Grid 12) := box27686_17_gram1045_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1045_run0_eq : (box27686_17_gram1044_left.bind (run row27686Orientation.signs 9 0x43714351a941974191735073a47154717031)) = box27686_17_gram1045_run0 := by decide +kernel

private theorem box27686_17_gram1045_run : box27686_17_gram1044_left.bind (run row27686Orientation.signs 9 0x43714351a941974191735073a47154717031) = box27686_17_gram1045_run0 :=
  box27686_17_gram1045_run0_eq

private def box27686_17_gram1045_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1045_run0 0 0 1 10 (137985745758451) false).map Grid.toRows)
private def box27686_17_gram1045_left : Option (Grid 12) := box27686_17_gram1045_leftRows.map Grid.ofRows
private theorem box27686_17_gram1045_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1045_run0 0 0 1 10 (137985745758451) false = box27686_17_gram1045_left := by decide +kernel

private def box27686_17_gram1045_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1045_run0 0 0 1 10 (137985745758451) true).map Grid.toRows)
private def box27686_17_gram1045_right : Option (Grid 12) := box27686_17_gram1045_rightRows.map Grid.ofRows
private theorem box27686_17_gram1045_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1045_run0 0 0 1 10 (137985745758451) true = box27686_17_gram1045_right := by decide +kernel

private def box27686_17_gram1046_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1045_left.bind (run row27686Orientation.signs 3 0xa341a471a051))).map Grid.toRows)
private def box27686_17_gram1046_run0 : Option (Grid 12) := box27686_17_gram1046_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1046_run0_eq : (box27686_17_gram1045_left.bind (run row27686Orientation.signs 3 0xa341a471a051)) = box27686_17_gram1046_run0 := by decide +kernel

private theorem box27686_17_gram1046_run : box27686_17_gram1045_left.bind (run row27686Orientation.signs 3 0xa341a471a051) = box27686_17_gram1046_run0 :=
  box27686_17_gram1046_run0_eq

private def box27686_17_gram1046_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1046_run0 0 0 3 7 (52111280490072) false).map Grid.toRows)
private def box27686_17_gram1046_left : Option (Grid 12) := box27686_17_gram1046_leftRows.map Grid.ofRows
private theorem box27686_17_gram1046_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1046_run0 0 0 3 7 (52111280490072) false = box27686_17_gram1046_left := by decide +kernel

private def box27686_17_gram1046_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1046_run0 0 0 3 7 (52111280490072) true).map Grid.toRows)
private def box27686_17_gram1046_right : Option (Grid 12) := box27686_17_gram1046_rightRows.map Grid.ofRows
private theorem box27686_17_gram1046_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1046_run0 0 0 3 7 (52111280490072) true = box27686_17_gram1046_right := by decide +kernel

private def box27686_17_gram1047_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1046_left.bind (run row27686Orientation.signs 22 0xa49087a3a983a341a490a98398a084a0984084308493a98380739871a940974087a3a073a341403143717031))).map Grid.toRows)
private def box27686_17_gram1047_run0 : Option (Grid 12) := box27686_17_gram1047_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1047_run0_eq : (box27686_17_gram1046_left.bind (run row27686Orientation.signs 22 0xa49087a3a983a341a490a98398a084a0984084308493a98380739871a940974087a3a073a341403143717031)) = box27686_17_gram1047_run0 := by decide +kernel

private theorem box27686_17_gram1047_run : box27686_17_gram1046_left.bind (run row27686Orientation.signs 22 0xa49087a3a983a341a490a98398a084a0984084308493a98380739871a940974087a3a073a341403143717031) = box27686_17_gram1047_run0 :=
  box27686_17_gram1047_run0_eq

private def box27686_17_gram1047_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1047_run0 0 0 1 7 (-103422215487223) false).map Grid.toRows)
private def box27686_17_gram1047_left : Option (Grid 12) := box27686_17_gram1047_leftRows.map Grid.ofRows
private theorem box27686_17_gram1047_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1047_run0 0 0 1 7 (-103422215487223) false = box27686_17_gram1047_left := by decide +kernel

private def box27686_17_gram1047_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1047_run0 0 0 1 7 (-103422215487223) true).map Grid.toRows)
private def box27686_17_gram1047_right : Option (Grid 12) := box27686_17_gram1047_rightRows.map Grid.ofRows
private theorem box27686_17_gram1047_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1047_run0 0 0 1 7 (-103422215487223) true = box27686_17_gram1047_right := by decide +kernel

private def box27686_17_gram1048_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1047_left.bind (run row27686Orientation.signs 11 0xa083a341a49080a4a08484938073a471847143717031))).map Grid.toRows)
private def box27686_17_gram1048_run0 : Option (Grid 12) := box27686_17_gram1048_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1048_run0_eq : (box27686_17_gram1047_left.bind (run row27686Orientation.signs 11 0xa083a341a49080a4a08484938073a471847143717031)) = box27686_17_gram1048_run0 := by decide +kernel

private theorem box27686_17_gram1048_run : box27686_17_gram1047_left.bind (run row27686Orientation.signs 11 0xa083a341a49080a4a08484938073a471847143717031) = box27686_17_gram1048_run0 :=
  box27686_17_gram1048_run0_eq

def box27686_17_gram1048 : Tree 12 := .close 11 0xa083a341a49080a4a08484938073a471847143717031
private theorem box27686_17_gram1048_checked : box27686_17_gram1048.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1047_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1048_run (by decide +kernel)

private def box27686_17_gram1049_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1047_right.bind (run row27686Orientation.signs 11 0x93a8a39898a3a9839873a341a940a0848493a4714371))).map Grid.toRows)
private def box27686_17_gram1049_run0 : Option (Grid 12) := box27686_17_gram1049_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1049_run0_eq : (box27686_17_gram1047_right.bind (run row27686Orientation.signs 11 0x93a8a39898a3a9839873a341a940a0848493a4714371)) = box27686_17_gram1049_run0 := by decide +kernel

private theorem box27686_17_gram1049_run : box27686_17_gram1047_right.bind (run row27686Orientation.signs 11 0x93a8a39898a3a9839873a341a940a0848493a4714371) = box27686_17_gram1049_run0 :=
  box27686_17_gram1049_run0_eq

def box27686_17_gram1049 : Tree 12 := .close 11 0x93a8a39898a3a9839873a341a940a0848493a4714371
private theorem box27686_17_gram1049_checked : box27686_17_gram1049.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1047_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1049_run (by decide +kernel)

def box27686_17_gram1047 : Tree 12 := .split 22 0xa49087a3a983a341a490a98398a084a0984084308493a98380739871a940974087a3a073a341403143717031 1 7 (-103422215487223) box27686_17_gram1048 box27686_17_gram1049
private theorem box27686_17_gram1047_checked : box27686_17_gram1047.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1046_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1047_run box27686_17_gram1047_left_eq box27686_17_gram1047_right_eq box27686_17_gram1048_checked box27686_17_gram1049_checked

private def box27686_17_gram1050_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1046_right.bind (run row27686Orientation.signs 4 0x9173403187a34371))).map Grid.toRows)
private def box27686_17_gram1050_run0 : Option (Grid 12) := box27686_17_gram1050_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1050_run0_eq : (box27686_17_gram1046_right.bind (run row27686Orientation.signs 4 0x9173403187a34371)) = box27686_17_gram1050_run0 := by decide +kernel

private theorem box27686_17_gram1050_run : box27686_17_gram1046_right.bind (run row27686Orientation.signs 4 0x9173403187a34371) = box27686_17_gram1050_run0 :=
  box27686_17_gram1050_run0_eq

private def box27686_17_gram1050_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1050_run0 0 0 1 7 (-103422215487223) false).map Grid.toRows)
private def box27686_17_gram1050_left : Option (Grid 12) := box27686_17_gram1050_leftRows.map Grid.ofRows
private theorem box27686_17_gram1050_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1050_run0 0 0 1 7 (-103422215487223) false = box27686_17_gram1050_left := by decide +kernel

private def box27686_17_gram1050_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1050_run0 0 0 1 7 (-103422215487223) true).map Grid.toRows)
private def box27686_17_gram1050_right : Option (Grid 12) := box27686_17_gram1050_rightRows.map Grid.ofRows
private theorem box27686_17_gram1050_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1050_run0 0 0 1 7 (-103422215487223) true = box27686_17_gram1050_right := by decide +kernel

private def box27686_17_gram1051_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1050_left.bind (run row27686Orientation.signs 23 0xa094a983907370519841a34184a09840974084a7a37584939173a0738073914375a1a47153714371873175317031))).map Grid.toRows)
private def box27686_17_gram1051_run0 : Option (Grid 12) := box27686_17_gram1051_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1051_run0_eq : (box27686_17_gram1050_left.bind (run row27686Orientation.signs 23 0xa094a983907370519841a34184a09840974084a7a37584939173a0738073914375a1a47153714371873175317031)) = box27686_17_gram1051_run0 := by decide +kernel

private theorem box27686_17_gram1051_run : box27686_17_gram1050_left.bind (run row27686Orientation.signs 23 0xa094a983907370519841a34184a09840974084a7a37584939173a0738073914375a1a47153714371873175317031) = box27686_17_gram1051_run0 :=
  box27686_17_gram1051_run0_eq

def box27686_17_gram1051 : Tree 12 := .close 23 0xa094a983907370519841a34184a09840974084a7a37584939173a0738073914375a1a47153714371873175317031
private theorem box27686_17_gram1051_checked : box27686_17_gram1051.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1050_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1051_run (by decide +kernel)

private def box27686_17_gram1052_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1050_right.bind (run row27686Orientation.signs 23 0x93a8a39898a3a9839873a34198a0a490a9409740a983a07380739871a3414031974087a39143a471a37143717031))).map Grid.toRows)
private def box27686_17_gram1052_run0 : Option (Grid 12) := box27686_17_gram1052_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1052_run0_eq : (box27686_17_gram1050_right.bind (run row27686Orientation.signs 23 0x93a8a39898a3a9839873a34198a0a490a9409740a983a07380739871a3414031974087a39143a471a37143717031)) = box27686_17_gram1052_run0 := by decide +kernel

private theorem box27686_17_gram1052_run : box27686_17_gram1050_right.bind (run row27686Orientation.signs 23 0x93a8a39898a3a9839873a34198a0a490a9409740a983a07380739871a3414031974087a39143a471a37143717031) = box27686_17_gram1052_run0 :=
  box27686_17_gram1052_run0_eq

def box27686_17_gram1052 : Tree 12 := .close 23 0x93a8a39898a3a9839873a34198a0a490a9409740a983a07380739871a3414031974087a39143a471a37143717031
private theorem box27686_17_gram1052_checked : box27686_17_gram1052.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1050_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1052_run (by decide +kernel)

def box27686_17_gram1050 : Tree 12 := .split 4 0x9173403187a34371 1 7 (-103422215487223) box27686_17_gram1051 box27686_17_gram1052
private theorem box27686_17_gram1050_checked : box27686_17_gram1050.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1046_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1050_run box27686_17_gram1050_left_eq box27686_17_gram1050_right_eq box27686_17_gram1051_checked box27686_17_gram1052_checked

def box27686_17_gram1046 : Tree 12 := .split 3 0xa341a471a051 3 7 (52111280490072) box27686_17_gram1047 box27686_17_gram1050
private theorem box27686_17_gram1046_checked : box27686_17_gram1046.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1045_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1046_run box27686_17_gram1046_left_eq box27686_17_gram1046_right_eq box27686_17_gram1047_checked box27686_17_gram1050_checked

private def box27686_17_gram1053_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1045_right.bind (run row27686Orientation.signs 1 0xa051))).map Grid.toRows)
private def box27686_17_gram1053_run0 : Option (Grid 12) := box27686_17_gram1053_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1053_run0_eq : (box27686_17_gram1045_right.bind (run row27686Orientation.signs 1 0xa051)) = box27686_17_gram1053_run0 := by decide +kernel

private theorem box27686_17_gram1053_run : box27686_17_gram1045_right.bind (run row27686Orientation.signs 1 0xa051) = box27686_17_gram1053_run0 :=
  box27686_17_gram1053_run0_eq

private def box27686_17_gram1053_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1053_run0 0 0 3 7 (52111280490072) false).map Grid.toRows)
private def box27686_17_gram1053_left : Option (Grid 12) := box27686_17_gram1053_leftRows.map Grid.ofRows
private theorem box27686_17_gram1053_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1053_run0 0 0 3 7 (52111280490072) false = box27686_17_gram1053_left := by decide +kernel

private def box27686_17_gram1053_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1053_run0 0 0 3 7 (52111280490072) true).map Grid.toRows)
private def box27686_17_gram1053_right : Option (Grid 12) := box27686_17_gram1053_rightRows.map Grid.ofRows
private theorem box27686_17_gram1053_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1053_run0 0 0 3 7 (52111280490072) true = box27686_17_gram1053_right := by decide +kernel

private theorem box27686_17_gram1054_run : box27686_17_gram1053_left.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram1053_left :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram1053_left

private def box27686_17_gram1054_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1053_left 0 0 1 7 (-103422215487223) false).map Grid.toRows)
private def box27686_17_gram1054_left : Option (Grid 12) := box27686_17_gram1054_leftRows.map Grid.ofRows
private theorem box27686_17_gram1054_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1053_left 0 0 1 7 (-103422215487223) false = box27686_17_gram1054_left := by decide +kernel

private def box27686_17_gram1054_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1053_left 0 0 1 7 (-103422215487223) true).map Grid.toRows)
private def box27686_17_gram1054_right : Option (Grid 12) := box27686_17_gram1054_rightRows.map Grid.ofRows
private theorem box27686_17_gram1054_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1053_left 0 0 1 7 (-103422215487223) true = box27686_17_gram1054_right := by decide +kernel

private def box27686_17_gram1055_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1054_left.bind (run row27686Orientation.signs 28 0x93a8a9839873a9409840974084a7a37587a375a3a073907380735371705150319740a37587a375a35371a341403175a1a471437175317031))).map Grid.toRows)
private def box27686_17_gram1055_run0 : Option (Grid 12) := box27686_17_gram1055_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1055_run0_eq : (box27686_17_gram1054_left.bind (run row27686Orientation.signs 28 0x93a8a9839873a9409840974084a7a37587a375a3a073907380735371705150319740a37587a375a35371a341403175a1a471437175317031)) = box27686_17_gram1055_run0 := by decide +kernel

private theorem box27686_17_gram1055_run : box27686_17_gram1054_left.bind (run row27686Orientation.signs 28 0x93a8a9839873a9409840974084a7a37587a375a3a073907380735371705150319740a37587a375a35371a341403175a1a471437175317031) = box27686_17_gram1055_run0 :=
  box27686_17_gram1055_run0_eq

def box27686_17_gram1055 : Tree 12 := .close 28 0x93a8a9839873a9409840974084a7a37587a375a3a073907380735371705150319740a37587a375a35371a341403175a1a471437175317031
private theorem box27686_17_gram1055_checked : box27686_17_gram1055.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1054_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1055_run (by decide +kernel)

private def box27686_17_gram1056_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1054_right.bind (run row27686Orientation.signs 5 0x92734031327043717031))).map Grid.toRows)
private def box27686_17_gram1056_run0 : Option (Grid 12) := box27686_17_gram1056_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1056_run0_eq : (box27686_17_gram1054_right.bind (run row27686Orientation.signs 5 0x92734031327043717031)) = box27686_17_gram1056_run0 := by decide +kernel

private theorem box27686_17_gram1056_run : box27686_17_gram1054_right.bind (run row27686Orientation.signs 5 0x92734031327043717031) = box27686_17_gram1056_run0 :=
  box27686_17_gram1056_run0_eq

private def box27686_17_gram1056_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1056_run0 0 0 1 10 (149506922515527) false).map Grid.toRows)
private def box27686_17_gram1056_left : Option (Grid 12) := box27686_17_gram1056_leftRows.map Grid.ofRows
private theorem box27686_17_gram1056_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1056_run0 0 0 1 10 (149506922515527) false = box27686_17_gram1056_left := by decide +kernel

private def box27686_17_gram1056_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1056_run0 0 0 1 10 (149506922515527) true).map Grid.toRows)
private def box27686_17_gram1056_right : Option (Grid 12) := box27686_17_gram1056_rightRows.map Grid.ofRows
private theorem box27686_17_gram1056_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1056_run0 0 0 1 10 (149506922515527) true = box27686_17_gram1056_right := by decide +kernel

private def box27686_17_gram1057_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1056_left.bind (run row27686Orientation.signs 15 0xa09490a3a9839873a341a9409840974084a787a380a3a073a471a051a341))).map Grid.toRows)
private def box27686_17_gram1057_run0 : Option (Grid 12) := box27686_17_gram1057_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1057_run0_eq : (box27686_17_gram1056_left.bind (run row27686Orientation.signs 15 0xa09490a3a9839873a341a9409840974084a787a380a3a073a471a051a341)) = box27686_17_gram1057_run0 := by decide +kernel

private theorem box27686_17_gram1057_run : box27686_17_gram1056_left.bind (run row27686Orientation.signs 15 0xa09490a3a9839873a341a9409840974084a787a380a3a073a471a051a341) = box27686_17_gram1057_run0 :=
  box27686_17_gram1057_run0_eq

def box27686_17_gram1057 : Tree 12 := .close 15 0xa09490a3a9839873a341a9409840974084a787a380a3a073a471a051a341
private theorem box27686_17_gram1057_checked : box27686_17_gram1057.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1056_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1057_run (by decide +kernel)

private def box27686_17_gram1058_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1056_right.bind (run row27686Orientation.signs 32 0x52b6b2a3ba83b573a2735273b792b3a9b3989873a9409740b79497a387a375a392a390a3a9835371a34192a032a0a940984084a787a375a380a3a273a073a471a051a341))).map Grid.toRows)
private def box27686_17_gram1058_run0 : Option (Grid 12) := box27686_17_gram1058_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1058_run0_eq : (box27686_17_gram1056_right.bind (run row27686Orientation.signs 32 0x52b6b2a3ba83b573a2735273b792b3a9b3989873a9409740b79497a387a375a392a390a3a9835371a34192a032a0a940984084a787a375a380a3a273a073a471a051a341)) = box27686_17_gram1058_run0 := by decide +kernel

private def box27686_17_gram1058_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1058_run0.bind (run row27686Orientation.signs 2 0x52b6b2a3))).map Grid.toRows)
private def box27686_17_gram1058_run32 : Option (Grid 12) := box27686_17_gram1058_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1058_run32_eq : (box27686_17_gram1058_run0.bind (run row27686Orientation.signs 2 0x52b6b2a3)) = box27686_17_gram1058_run32 := by decide +kernel

private theorem box27686_17_gram1058_run : box27686_17_gram1056_right.bind (run row27686Orientation.signs 34 0x52b6b2a3ba83b573a2735273b792b3a9b3989873a9409740b79497a387a375a392a390a3a9835371a34192a032a0a940984084a787a375a380a3a273a073a471a051a341) = box27686_17_gram1058_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x52b6b2a3ba83b573a2735273b792b3a9b3989873a9409740b79497a387a375a392a390a3a9835371a34192a032a0a940984084a787a375a380a3a273a073a471a051a341 box27686_17_gram1058_run0_eq (box27686_17_gram1058_run32_eq)

def box27686_17_gram1058 : Tree 12 := .close 34 0x52b6b2a3ba83b573a2735273b792b3a9b3989873a9409740b79497a387a375a392a390a3a9835371a34192a032a0a940984084a787a375a380a3a273a073a471a051a341
private theorem box27686_17_gram1058_checked : box27686_17_gram1058.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1056_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1058_run (by decide +kernel)

def box27686_17_gram1056 : Tree 12 := .split 5 0x92734031327043717031 1 10 (149506922515527) box27686_17_gram1057 box27686_17_gram1058
private theorem box27686_17_gram1056_checked : box27686_17_gram1056.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1054_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1056_run box27686_17_gram1056_left_eq box27686_17_gram1056_right_eq box27686_17_gram1057_checked box27686_17_gram1058_checked

def box27686_17_gram1054 : Tree 12 := .split 0 0x0 1 7 (-103422215487223) box27686_17_gram1055 box27686_17_gram1056
private theorem box27686_17_gram1054_checked : box27686_17_gram1054.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1053_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1054_run box27686_17_gram1054_left_eq box27686_17_gram1054_right_eq box27686_17_gram1055_checked box27686_17_gram1056_checked

private def box27686_17_gram1059_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1053_right.bind (run row27686Orientation.signs 2 0x32717531))).map Grid.toRows)
private def box27686_17_gram1059_run0 : Option (Grid 12) := box27686_17_gram1059_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1059_run0_eq : (box27686_17_gram1053_right.bind (run row27686Orientation.signs 2 0x32717531)) = box27686_17_gram1059_run0 := by decide +kernel

private theorem box27686_17_gram1059_run : box27686_17_gram1053_right.bind (run row27686Orientation.signs 2 0x32717531) = box27686_17_gram1059_run0 :=
  box27686_17_gram1059_run0_eq

private def box27686_17_gram1059_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1059_run0 0 0 1 7 (-103422215487223) false).map Grid.toRows)
private def box27686_17_gram1059_left : Option (Grid 12) := box27686_17_gram1059_leftRows.map Grid.ofRows
private theorem box27686_17_gram1059_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1059_run0 0 0 1 7 (-103422215487223) false = box27686_17_gram1059_left := by decide +kernel

private def box27686_17_gram1059_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1059_run0 0 0 1 7 (-103422215487223) true).map Grid.toRows)
private def box27686_17_gram1059_right : Option (Grid 12) := box27686_17_gram1059_rightRows.map Grid.ofRows
private theorem box27686_17_gram1059_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1059_run0 0 0 1 7 (-103422215487223) true = box27686_17_gram1059_right := by decide +kernel

private def box27686_17_gram1060_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1059_left.bind (run row27686Orientation.signs 3 0xa17575a17531))).map Grid.toRows)
private def box27686_17_gram1060_run0 : Option (Grid 12) := box27686_17_gram1060_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1060_run0_eq : (box27686_17_gram1059_left.bind (run row27686Orientation.signs 3 0xa17575a17531)) = box27686_17_gram1060_run0 := by decide +kernel

private theorem box27686_17_gram1060_run : box27686_17_gram1059_left.bind (run row27686Orientation.signs 3 0xa17575a17531) = box27686_17_gram1060_run0 :=
  box27686_17_gram1060_run0_eq

def box27686_17_gram1060 : Tree 12 := .close 3 0xa17575a17531
private theorem box27686_17_gram1060_checked : box27686_17_gram1060.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1059_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1060_run (by decide +kernel)

private def box27686_17_gram1061_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1059_right.bind (run row27686Orientation.signs 14 0x637254313270a3755371705140318073507375a1a471637143717031))).map Grid.toRows)
private def box27686_17_gram1061_run0 : Option (Grid 12) := box27686_17_gram1061_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1061_run0_eq : (box27686_17_gram1059_right.bind (run row27686Orientation.signs 14 0x637254313270a3755371705140318073507375a1a471637143717031)) = box27686_17_gram1061_run0 := by decide +kernel

private theorem box27686_17_gram1061_run : box27686_17_gram1059_right.bind (run row27686Orientation.signs 14 0x637254313270a3755371705140318073507375a1a471637143717031) = box27686_17_gram1061_run0 :=
  box27686_17_gram1061_run0_eq

private def box27686_17_gram1061_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1061_run0 0 0 1 10 (149506922515527) false).map Grid.toRows)
private def box27686_17_gram1061_left : Option (Grid 12) := box27686_17_gram1061_leftRows.map Grid.ofRows
private theorem box27686_17_gram1061_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1061_run0 0 0 1 10 (149506922515527) false = box27686_17_gram1061_left := by decide +kernel

private def box27686_17_gram1061_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1061_run0 0 0 1 10 (149506922515527) true).map Grid.toRows)
private def box27686_17_gram1061_right : Option (Grid 12) := box27686_17_gram1061_rightRows.map Grid.ofRows
private theorem box27686_17_gram1061_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1061_run0 0 0 1 10 (149506922515527) true = box27686_17_gram1061_right := by decide +kernel

private def box27686_17_gram1062_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1061_left.bind (run row27686Orientation.signs 15 0x93a898a3a9839873a341a9409840974084a787a380a3a073a471a051a341))).map Grid.toRows)
private def box27686_17_gram1062_run0 : Option (Grid 12) := box27686_17_gram1062_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1062_run0_eq : (box27686_17_gram1061_left.bind (run row27686Orientation.signs 15 0x93a898a3a9839873a341a9409840974084a787a380a3a073a471a051a341)) = box27686_17_gram1062_run0 := by decide +kernel

private theorem box27686_17_gram1062_run : box27686_17_gram1061_left.bind (run row27686Orientation.signs 15 0x93a898a3a9839873a341a9409840974084a787a380a3a073a471a051a341) = box27686_17_gram1062_run0 :=
  box27686_17_gram1062_run0_eq

def box27686_17_gram1062 : Tree 12 := .close 15 0x93a898a3a9839873a341a9409840974084a787a380a3a073a471a051a341
private theorem box27686_17_gram1062_checked : box27686_17_gram1062.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1061_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1062_run (by decide +kernel)

private def box27686_17_gram1063_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1061_right.bind (run row27686Orientation.signs 32 0x218686a561a582a3819398738573a273827391737351a341a62132a086b961a5a3754375917497a387a396a375a3a9839873a2732173a653635254715371a34132a0a9409840974084a743a7a675a37587a3a2735273a07375a1a471a451a051a341))).map Grid.toRows)
private def box27686_17_gram1063_run0 : Option (Grid 12) := box27686_17_gram1063_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1063_run0_eq : (box27686_17_gram1061_right.bind (run row27686Orientation.signs 32 0x218686a561a582a3819398738573a273827391737351a341a62132a086b961a5a3754375917497a387a396a375a3a9839873a2732173a653635254715371a34132a0a9409840974084a743a7a675a37587a3a2735273a07375a1a471a451a051a341)) = box27686_17_gram1063_run0 := by decide +kernel

private def box27686_17_gram1063_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1063_run0.bind (run row27686Orientation.signs 17 0x218686a561a582a3819398738573a273827391737351a341a62132a086b961a5a375))).map Grid.toRows)
private def box27686_17_gram1063_run32 : Option (Grid 12) := box27686_17_gram1063_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1063_run32_eq : (box27686_17_gram1063_run0.bind (run row27686Orientation.signs 17 0x218686a561a582a3819398738573a273827391737351a341a62132a086b961a5a375)) = box27686_17_gram1063_run32 := by decide +kernel

private theorem box27686_17_gram1063_run : box27686_17_gram1061_right.bind (run row27686Orientation.signs 49 0x218686a561a582a3819398738573a273827391737351a341a62132a086b961a5a3754375917497a387a396a375a3a9839873a2732173a653635254715371a34132a0a9409840974084a743a7a675a37587a3a2735273a07375a1a471a451a051a341) = box27686_17_gram1063_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x218686a561a582a3819398738573a273827391737351a341a62132a086b961a5a3754375917497a387a396a375a3a9839873a2732173a653635254715371a34132a0a9409840974084a743a7a675a37587a3a2735273a07375a1a471a451a051a341 box27686_17_gram1063_run0_eq (box27686_17_gram1063_run32_eq)

def box27686_17_gram1063 : Tree 12 := .close 49 0x218686a561a582a3819398738573a273827391737351a341a62132a086b961a5a3754375917497a387a396a375a3a9839873a2732173a653635254715371a34132a0a9409840974084a743a7a675a37587a3a2735273a07375a1a471a451a051a341
private theorem box27686_17_gram1063_checked : box27686_17_gram1063.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1061_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1063_run (by decide +kernel)

def box27686_17_gram1061 : Tree 12 := .split 14 0x637254313270a3755371705140318073507375a1a471637143717031 1 10 (149506922515527) box27686_17_gram1062 box27686_17_gram1063
private theorem box27686_17_gram1061_checked : box27686_17_gram1061.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1059_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1061_run box27686_17_gram1061_left_eq box27686_17_gram1061_right_eq box27686_17_gram1062_checked box27686_17_gram1063_checked

def box27686_17_gram1059 : Tree 12 := .split 2 0x32717531 1 7 (-103422215487223) box27686_17_gram1060 box27686_17_gram1061
private theorem box27686_17_gram1059_checked : box27686_17_gram1059.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1053_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1059_run box27686_17_gram1059_left_eq box27686_17_gram1059_right_eq box27686_17_gram1060_checked box27686_17_gram1061_checked

def box27686_17_gram1053 : Tree 12 := .split 1 0xa051 3 7 (52111280490072) box27686_17_gram1054 box27686_17_gram1059
private theorem box27686_17_gram1053_checked : box27686_17_gram1053.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1045_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1053_run box27686_17_gram1053_left_eq box27686_17_gram1053_right_eq box27686_17_gram1054_checked box27686_17_gram1059_checked

def box27686_17_gram1045 : Tree 12 := .split 9 0x43714351a941974191735073a47154717031 1 10 (137985745758451) box27686_17_gram1046 box27686_17_gram1053
theorem box27686_17_gram1045_checked : box27686_17_gram1045.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1044_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1045_run box27686_17_gram1045_left_eq box27686_17_gram1045_right_eq box27686_17_gram1046_checked box27686_17_gram1053_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
