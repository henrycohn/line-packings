module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box30.Bounds

/-! # Gram checks for row 12112 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_30_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram122_right.bind (run row12112Orientation.signs 8 0x92719172713292867283726386322130))).map Grid.toRows)
private def box12112_30_gram154_run0 : Option (Grid 12) := box12112_30_gram154_run0Rows.map Grid.ofRows
private theorem box12112_30_gram154_run0_eq : (box12112_30_gram122_right.bind (run row12112Orientation.signs 8 0x92719172713292867283726386322130)) = box12112_30_gram154_run0 := by decide +kernel

private theorem box12112_30_gram154_run : box12112_30_gram122_right.bind (run row12112Orientation.signs 8 0x92719172713292867283726386322130) = box12112_30_gram154_run0 :=
  box12112_30_gram154_run0_eq

private def box12112_30_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram154_run0 0 0 3 6 (-36849439290305) false).map Grid.toRows)
private def box12112_30_gram154_left : Option (Grid 12) := box12112_30_gram154_leftRows.map Grid.ofRows
private theorem box12112_30_gram154_left_eq : splitChild? row12112Orientation.signs box12112_30_gram154_run0 0 0 3 6 (-36849439290305) false = box12112_30_gram154_left := by decide +kernel

private def box12112_30_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram154_run0 0 0 3 6 (-36849439290305) true).map Grid.toRows)
private def box12112_30_gram154_right : Option (Grid 12) := box12112_30_gram154_rightRows.map Grid.ofRows
private theorem box12112_30_gram154_right_eq : splitChild? row12112Orientation.signs box12112_30_gram154_run0 0 0 3 6 (-36849439290305) true = box12112_30_gram154_right := by decide +kernel

private def box12112_30_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram154_left.bind (run row12112Orientation.signs 11 0x82969263936286329271829692869176768386326132))).map Grid.toRows)
private def box12112_30_gram155_run0 : Option (Grid 12) := box12112_30_gram155_run0Rows.map Grid.ofRows
private theorem box12112_30_gram155_run0_eq : (box12112_30_gram154_left.bind (run row12112Orientation.signs 11 0x82969263936286329271829692869176768386326132)) = box12112_30_gram155_run0 := by decide +kernel

private theorem box12112_30_gram155_run : box12112_30_gram154_left.bind (run row12112Orientation.signs 11 0x82969263936286329271829692869176768386326132) = box12112_30_gram155_run0 :=
  box12112_30_gram155_run0_eq

def box12112_30_gram155 : Tree 12 := .close 11 0x82969263936286329271829692869176768386326132
private theorem box12112_30_gram155_checked : box12112_30_gram155.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram154_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram155_run (by decide +kernel)

private def box12112_30_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram154_right.bind (run row12112Orientation.signs 2 0x86736132))).map Grid.toRows)
private def box12112_30_gram156_run0 : Option (Grid 12) := box12112_30_gram156_run0Rows.map Grid.ofRows
private theorem box12112_30_gram156_run0_eq : (box12112_30_gram154_right.bind (run row12112Orientation.signs 2 0x86736132)) = box12112_30_gram156_run0 := by decide +kernel

private theorem box12112_30_gram156_run : box12112_30_gram154_right.bind (run row12112Orientation.signs 2 0x86736132) = box12112_30_gram156_run0 :=
  box12112_30_gram156_run0_eq

private def box12112_30_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram156_run0 0 0 2 8 (-149625240865760) false).map Grid.toRows)
private def box12112_30_gram156_left : Option (Grid 12) := box12112_30_gram156_leftRows.map Grid.ofRows
private theorem box12112_30_gram156_left_eq : splitChild? row12112Orientation.signs box12112_30_gram156_run0 0 0 2 8 (-149625240865760) false = box12112_30_gram156_left := by decide +kernel

private def box12112_30_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram156_run0 0 0 2 8 (-149625240865760) true).map Grid.toRows)
private def box12112_30_gram156_right : Option (Grid 12) := box12112_30_gram156_rightRows.map Grid.ofRows
private theorem box12112_30_gram156_right_eq : splitChild? row12112Orientation.signs box12112_30_gram156_run0 0 0 2 8 (-149625240865760) true = box12112_30_gram156_right := by decide +kernel

private def box12112_30_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram156_left.bind (run row12112Orientation.signs 3 0x719676838632))).map Grid.toRows)
private def box12112_30_gram157_run0 : Option (Grid 12) := box12112_30_gram157_run0Rows.map Grid.ofRows
private theorem box12112_30_gram157_run0_eq : (box12112_30_gram156_left.bind (run row12112Orientation.signs 3 0x719676838632)) = box12112_30_gram157_run0 := by decide +kernel

private theorem box12112_30_gram157_run : box12112_30_gram156_left.bind (run row12112Orientation.signs 3 0x719676838632) = box12112_30_gram157_run0 :=
  box12112_30_gram157_run0_eq

def box12112_30_gram157 : Tree 12 := .close 3 0x719676838632
private theorem box12112_30_gram157_checked : box12112_30_gram157.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram156_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram157_run (by decide +kernel)

private def box12112_30_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram156_right.bind (run row12112Orientation.signs 18 0x619464816197819676837183869284919271619881969286819391838692936292868132))).map Grid.toRows)
private def box12112_30_gram158_run0 : Option (Grid 12) := box12112_30_gram158_run0Rows.map Grid.ofRows
private theorem box12112_30_gram158_run0_eq : (box12112_30_gram156_right.bind (run row12112Orientation.signs 18 0x619464816197819676837183869284919271619881969286819391838692936292868132)) = box12112_30_gram158_run0 := by decide +kernel

private theorem box12112_30_gram158_run : box12112_30_gram156_right.bind (run row12112Orientation.signs 18 0x619464816197819676837183869284919271619881969286819391838692936292868132) = box12112_30_gram158_run0 :=
  box12112_30_gram158_run0_eq

def box12112_30_gram158 : Tree 12 := .close 18 0x619464816197819676837183869284919271619881969286819391838692936292868132
private theorem box12112_30_gram158_checked : box12112_30_gram158.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram156_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram158_run (by decide +kernel)

def box12112_30_gram156 : Tree 12 := .split 2 0x86736132 2 8 (-149625240865760) box12112_30_gram157 box12112_30_gram158
private theorem box12112_30_gram156_checked : box12112_30_gram156.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram154_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram156_run box12112_30_gram156_left_eq box12112_30_gram156_right_eq box12112_30_gram157_checked box12112_30_gram158_checked

def box12112_30_gram154 : Tree 12 := .split 8 0x92719172713292867283726386322130 3 6 (-36849439290305) box12112_30_gram155 box12112_30_gram156
theorem box12112_30_gram154_checked : box12112_30_gram154.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram122_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram154_run box12112_30_gram154_left_eq box12112_30_gram154_right_eq box12112_30_gram155_checked box12112_30_gram156_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
