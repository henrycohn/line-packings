module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box31.Bounds

/-! # Gram checks for row 12112 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_31_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram124_right.bind (run row12112Orientation.signs 15 0x927191839362927191839362927171327283726381528632813251322130))).map Grid.toRows)
private def box12112_31_gram156_run0 : Option (Grid 12) := box12112_31_gram156_run0Rows.map Grid.ofRows
private theorem box12112_31_gram156_run0_eq : (box12112_31_gram124_right.bind (run row12112Orientation.signs 15 0x927191839362927191839362927171327283726381528632813251322130)) = box12112_31_gram156_run0 := by decide +kernel

private theorem box12112_31_gram156_run : box12112_31_gram124_right.bind (run row12112Orientation.signs 15 0x927191839362927191839362927171327283726381528632813251322130) = box12112_31_gram156_run0 :=
  box12112_31_gram156_run0_eq

private def box12112_31_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram156_run0 0 0 3 6 (-36345323343147) false).map Grid.toRows)
private def box12112_31_gram156_left : Option (Grid 12) := box12112_31_gram156_leftRows.map Grid.ofRows
private theorem box12112_31_gram156_left_eq : splitChild? row12112Orientation.signs box12112_31_gram156_run0 0 0 3 6 (-36345323343147) false = box12112_31_gram156_left := by decide +kernel

private def box12112_31_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram156_run0 0 0 3 6 (-36345323343147) true).map Grid.toRows)
private def box12112_31_gram156_right : Option (Grid 12) := box12112_31_gram156_rightRows.map Grid.ofRows
private theorem box12112_31_gram156_right_eq : splitChild? row12112Orientation.signs box12112_31_gram156_run0 0 0 3 6 (-36345323343147) true = box12112_31_gram156_right := by decide +kernel

private def box12112_31_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram156_left.bind (run row12112Orientation.signs 16 0x6198819686928632813292716198829681969286917686737263863276326132))).map Grid.toRows)
private def box12112_31_gram157_run0 : Option (Grid 12) := box12112_31_gram157_run0Rows.map Grid.ofRows
private theorem box12112_31_gram157_run0_eq : (box12112_31_gram156_left.bind (run row12112Orientation.signs 16 0x6198819686928632813292716198829681969286917686737263863276326132)) = box12112_31_gram157_run0 := by decide +kernel

private theorem box12112_31_gram157_run : box12112_31_gram156_left.bind (run row12112Orientation.signs 16 0x6198819686928632813292716198829681969286917686737263863276326132) = box12112_31_gram157_run0 :=
  box12112_31_gram157_run0_eq

def box12112_31_gram157 : Tree 12 := .close 16 0x6198819686928632813292716198829681969286917686737263863276326132
private theorem box12112_31_gram157_checked : box12112_31_gram157.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram156_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram157_run (by decide +kernel)

private def box12112_31_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram156_right.bind (run row12112Orientation.signs 12 0x403184914391819393629271918393629286867361326032))).map Grid.toRows)
private def box12112_31_gram158_run0 : Option (Grid 12) := box12112_31_gram158_run0Rows.map Grid.ofRows
private theorem box12112_31_gram158_run0_eq : (box12112_31_gram156_right.bind (run row12112Orientation.signs 12 0x403184914391819393629271918393629286867361326032)) = box12112_31_gram158_run0 := by decide +kernel

private theorem box12112_31_gram158_run : box12112_31_gram156_right.bind (run row12112Orientation.signs 12 0x403184914391819393629271918393629286867361326032) = box12112_31_gram158_run0 :=
  box12112_31_gram158_run0_eq

private def box12112_31_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram158_run0 0 0 2 8 (-149451989661431) false).map Grid.toRows)
private def box12112_31_gram158_left : Option (Grid 12) := box12112_31_gram158_leftRows.map Grid.ofRows
private theorem box12112_31_gram158_left_eq : splitChild? row12112Orientation.signs box12112_31_gram158_run0 0 0 2 8 (-149451989661431) false = box12112_31_gram158_left := by decide +kernel

private def box12112_31_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram158_run0 0 0 2 8 (-149451989661431) true).map Grid.toRows)
private def box12112_31_gram158_right : Option (Grid 12) := box12112_31_gram158_rightRows.map Grid.ofRows
private theorem box12112_31_gram158_right_eq : splitChild? row12112Orientation.signs box12112_31_gram158_run0 0 0 2 8 (-149451989661431) true = box12112_31_gram158_right := by decide +kernel

private def box12112_31_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram158_left.bind (run row12112Orientation.signs 3 0x719676838632))).map Grid.toRows)
private def box12112_31_gram159_run0 : Option (Grid 12) := box12112_31_gram159_run0Rows.map Grid.ofRows
private theorem box12112_31_gram159_run0_eq : (box12112_31_gram158_left.bind (run row12112Orientation.signs 3 0x719676838632)) = box12112_31_gram159_run0 := by decide +kernel

private theorem box12112_31_gram159_run : box12112_31_gram158_left.bind (run row12112Orientation.signs 3 0x719676838632) = box12112_31_gram159_run0 :=
  box12112_31_gram159_run0_eq

def box12112_31_gram159 : Tree 12 := .close 3 0x719676838632
private theorem box12112_31_gram159_checked : box12112_31_gram159.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram158_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram159_run (by decide +kernel)

private def box12112_31_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram158_right.bind (run row12112Orientation.signs 12 0x619464816480619881968692849140818196928691838132))).map Grid.toRows)
private def box12112_31_gram160_run0 : Option (Grid 12) := box12112_31_gram160_run0Rows.map Grid.ofRows
private theorem box12112_31_gram160_run0_eq : (box12112_31_gram158_right.bind (run row12112Orientation.signs 12 0x619464816480619881968692849140818196928691838132)) = box12112_31_gram160_run0 := by decide +kernel

private theorem box12112_31_gram160_run : box12112_31_gram158_right.bind (run row12112Orientation.signs 12 0x619464816480619881968692849140818196928691838132) = box12112_31_gram160_run0 :=
  box12112_31_gram160_run0_eq

def box12112_31_gram160 : Tree 12 := .close 12 0x619464816480619881968692849140818196928691838132
private theorem box12112_31_gram160_checked : box12112_31_gram160.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram158_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram160_run (by decide +kernel)

def box12112_31_gram158 : Tree 12 := .split 12 0x403184914391819393629271918393629286867361326032 2 8 (-149451989661431) box12112_31_gram159 box12112_31_gram160
private theorem box12112_31_gram158_checked : box12112_31_gram158.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram156_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram158_run box12112_31_gram158_left_eq box12112_31_gram158_right_eq box12112_31_gram159_checked box12112_31_gram160_checked

def box12112_31_gram156 : Tree 12 := .split 15 0x927191839362927191839362927171327283726381528632813251322130 3 6 (-36345323343147) box12112_31_gram157 box12112_31_gram158
theorem box12112_31_gram156_checked : box12112_31_gram156.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram124_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram156_run box12112_31_gram156_left_eq box12112_31_gram156_right_eq box12112_31_gram157_checked box12112_31_gram158_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
