module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.Bounds

/-! # Gram checks for row 12112 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_24_gram578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram474_right.bind (run row12112Orientation.signs 4 0x6130428560828652))).map Grid.toRows)
private def box12112_24_gram578_run0 : Option (Grid 12) := box12112_24_gram578_run0Rows.map Grid.ofRows
private theorem box12112_24_gram578_run0_eq : (box12112_24_gram474_right.bind (run row12112Orientation.signs 4 0x6130428560828652)) = box12112_24_gram578_run0 := by decide +kernel

private theorem box12112_24_gram578_run : box12112_24_gram474_right.bind (run row12112Orientation.signs 4 0x6130428560828652) = box12112_24_gram578_run0 :=
  box12112_24_gram578_run0_eq

private def box12112_24_gram578_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram578_run0 0 0 2 3 (58483156332686) false).map Grid.toRows)
private def box12112_24_gram578_left : Option (Grid 12) := box12112_24_gram578_leftRows.map Grid.ofRows
private theorem box12112_24_gram578_left_eq : splitChild? row12112Orientation.signs box12112_24_gram578_run0 0 0 2 3 (58483156332686) false = box12112_24_gram578_left := by decide +kernel

private def box12112_24_gram578_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram578_run0 0 0 2 3 (58483156332686) true).map Grid.toRows)
private def box12112_24_gram578_right : Option (Grid 12) := box12112_24_gram578_rightRows.map Grid.ofRows
private theorem box12112_24_gram578_right_eq : splitChild? row12112Orientation.signs box12112_24_gram578_run0 0 0 2 3 (58483156332686) true = box12112_24_gram578_right := by decide +kernel

private def box12112_24_gram579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram578_left.bind (run row12112Orientation.signs 3 0x865286326532))).map Grid.toRows)
private def box12112_24_gram579_run0 : Option (Grid 12) := box12112_24_gram579_run0Rows.map Grid.ofRows
private theorem box12112_24_gram579_run0_eq : (box12112_24_gram578_left.bind (run row12112Orientation.signs 3 0x865286326532)) = box12112_24_gram579_run0 := by decide +kernel

private theorem box12112_24_gram579_run : box12112_24_gram578_left.bind (run row12112Orientation.signs 3 0x865286326532) = box12112_24_gram579_run0 :=
  box12112_24_gram579_run0_eq

def box12112_24_gram579 : Tree 12 := .close 3 0x865286326532
private theorem box12112_24_gram579_checked : box12112_24_gram579.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram578_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram579_run (by decide +kernel)

private def box12112_24_gram580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram578_right.bind (run row12112Orientation.signs 11 0x40314321402142854381842142108163813261322130))).map Grid.toRows)
private def box12112_24_gram580_run0 : Option (Grid 12) := box12112_24_gram580_run0Rows.map Grid.ofRows
private theorem box12112_24_gram580_run0_eq : (box12112_24_gram578_right.bind (run row12112Orientation.signs 11 0x40314321402142854381842142108163813261322130)) = box12112_24_gram580_run0 := by decide +kernel

private theorem box12112_24_gram580_run : box12112_24_gram578_right.bind (run row12112Orientation.signs 11 0x40314321402142854381842142108163813261322130) = box12112_24_gram580_run0 :=
  box12112_24_gram580_run0_eq

def box12112_24_gram580 : Tree 12 := .close 11 0x40314321402142854381842142108163813261322130
private theorem box12112_24_gram580_checked : box12112_24_gram580.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram578_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram580_run (by decide +kernel)

def box12112_24_gram578 : Tree 12 := .split 4 0x6130428560828652 2 3 (58483156332686) box12112_24_gram579 box12112_24_gram580
theorem box12112_24_gram578_checked : box12112_24_gram578.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram474_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram578_run box12112_24_gram578_left_eq box12112_24_gram578_right_eq box12112_24_gram579_checked box12112_24_gram580_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
