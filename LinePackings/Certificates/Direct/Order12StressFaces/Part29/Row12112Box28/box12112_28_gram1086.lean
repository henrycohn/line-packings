module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.Bounds

/-! # Gram checks for row 12112 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_28_gram1086_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1048_right.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
private def box12112_28_gram1086_run0 : Option (Grid 12) := box12112_28_gram1086_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1086_run0_eq : (box12112_28_gram1048_right.bind (run row12112Orientation.signs 1 0x6582)) = box12112_28_gram1086_run0 := by decide +kernel

private theorem box12112_28_gram1086_run : box12112_28_gram1048_right.bind (run row12112Orientation.signs 1 0x6582) = box12112_28_gram1086_run0 :=
  box12112_28_gram1086_run0_eq

private def box12112_28_gram1086_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1086_run0 0 0 2 3 (60485458353265) false).map Grid.toRows)
private def box12112_28_gram1086_left : Option (Grid 12) := box12112_28_gram1086_leftRows.map Grid.ofRows
private theorem box12112_28_gram1086_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1086_run0 0 0 2 3 (60485458353265) false = box12112_28_gram1086_left := by decide +kernel

private def box12112_28_gram1086_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1086_run0 0 0 2 3 (60485458353265) true).map Grid.toRows)
private def box12112_28_gram1086_right : Option (Grid 12) := box12112_28_gram1086_rightRows.map Grid.ofRows
private theorem box12112_28_gram1086_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1086_run0 0 0 2 3 (60485458353265) true = box12112_28_gram1086_right := by decide +kernel

private def box12112_28_gram1087_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1086_left.bind (run row12112Orientation.signs 7 0x6052653265825062862060826032))).map Grid.toRows)
private def box12112_28_gram1087_run0 : Option (Grid 12) := box12112_28_gram1087_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1087_run0_eq : (box12112_28_gram1086_left.bind (run row12112Orientation.signs 7 0x6052653265825062862060826032)) = box12112_28_gram1087_run0 := by decide +kernel

private theorem box12112_28_gram1087_run : box12112_28_gram1086_left.bind (run row12112Orientation.signs 7 0x6052653265825062862060826032) = box12112_28_gram1087_run0 :=
  box12112_28_gram1087_run0_eq

def box12112_28_gram1087 : Tree 12 := .close 7 0x6052653265825062862060826032
private theorem box12112_28_gram1087_checked : box12112_28_gram1087.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1086_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1087_run (by decide +kernel)

private def box12112_28_gram1088_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1086_right.bind (run row12112Orientation.signs 32 0x1083806281328231817070837063806286326320768386736082863276306320867360828632763063206082867386327630632060828673763063206082867376306320608260322130))).map Grid.toRows)
private def box12112_28_gram1088_run0 : Option (Grid 12) := box12112_28_gram1088_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1088_run0_eq : (box12112_28_gram1086_right.bind (run row12112Orientation.signs 32 0x1083806281328231817070837063806286326320768386736082863276306320867360828632763063206082867386327630632060828673763063206082867376306320608260322130)) = box12112_28_gram1088_run0 := by decide +kernel

private def box12112_28_gram1088_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1088_run0.bind (run row12112Orientation.signs 5 0x10838062813282318170))).map Grid.toRows)
private def box12112_28_gram1088_run32 : Option (Grid 12) := box12112_28_gram1088_run32Rows.map Grid.ofRows
private theorem box12112_28_gram1088_run32_eq : (box12112_28_gram1088_run0.bind (run row12112Orientation.signs 5 0x10838062813282318170)) = box12112_28_gram1088_run32 := by decide +kernel

private theorem box12112_28_gram1088_run : box12112_28_gram1086_right.bind (run row12112Orientation.signs 37 0x1083806281328231817070837063806286326320768386736082863276306320867360828632763063206082867386327630632060828673763063206082867376306320608260322130) = box12112_28_gram1088_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0x1083806281328231817070837063806286326320768386736082863276306320867360828632763063206082867386327630632060828673763063206082867376306320608260322130 box12112_28_gram1088_run0_eq (box12112_28_gram1088_run32_eq)

def box12112_28_gram1088 : Tree 12 := .close 37 0x1083806281328231817070837063806286326320768386736082863276306320867360828632763063206082867386327630632060828673763063206082867376306320608260322130
private theorem box12112_28_gram1088_checked : box12112_28_gram1088.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1086_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1088_run (by decide +kernel)

def box12112_28_gram1086 : Tree 12 := .split 1 0x6582 2 3 (60485458353265) box12112_28_gram1087 box12112_28_gram1088
theorem box12112_28_gram1086_checked : box12112_28_gram1086.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1048_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1086_run box12112_28_gram1086_left_eq box12112_28_gram1086_right_eq box12112_28_gram1087_checked box12112_28_gram1088_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
