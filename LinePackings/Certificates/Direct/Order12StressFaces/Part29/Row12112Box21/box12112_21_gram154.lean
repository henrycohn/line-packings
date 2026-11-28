module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box21.Bounds

/-! # Gram checks for row 12112 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_21_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram92_right.bind (run row12112Orientation.signs 6 0x927191727283726360322130))).map Grid.toRows)
private def box12112_21_gram154_run0 : Option (Grid 12) := box12112_21_gram154_run0Rows.map Grid.ofRows
private theorem box12112_21_gram154_run0_eq : (box12112_21_gram92_right.bind (run row12112Orientation.signs 6 0x927191727283726360322130)) = box12112_21_gram154_run0 := by decide +kernel

private theorem box12112_21_gram154_run : box12112_21_gram92_right.bind (run row12112Orientation.signs 6 0x927191727283726360322130) = box12112_21_gram154_run0 :=
  box12112_21_gram154_run0_eq

private def box12112_21_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram154_run0 0 0 3 6 (-53188228579910) false).map Grid.toRows)
private def box12112_21_gram154_left : Option (Grid 12) := box12112_21_gram154_leftRows.map Grid.ofRows
private theorem box12112_21_gram154_left_eq : splitChild? row12112Orientation.signs box12112_21_gram154_run0 0 0 3 6 (-53188228579910) false = box12112_21_gram154_left := by decide +kernel

private def box12112_21_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram154_run0 0 0 3 6 (-53188228579910) true).map Grid.toRows)
private def box12112_21_gram154_right : Option (Grid 12) := box12112_21_gram154_rightRows.map Grid.ofRows
private theorem box12112_21_gram154_right_eq : splitChild? row12112Orientation.signs box12112_21_gram154_run0 0 0 3 6 (-53188228579910) true = box12112_21_gram154_right := by decide +kernel

private def box12112_21_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram154_left.bind (run row12112Orientation.signs 20 0x92769285768395628652659882969286956286329271829672838632713282968673726386326532))).map Grid.toRows)
private def box12112_21_gram155_run0 : Option (Grid 12) := box12112_21_gram155_run0Rows.map Grid.ofRows
private theorem box12112_21_gram155_run0_eq : (box12112_21_gram154_left.bind (run row12112Orientation.signs 20 0x92769285768395628652659882969286956286329271829672838632713282968673726386326532)) = box12112_21_gram155_run0 := by decide +kernel

private theorem box12112_21_gram155_run : box12112_21_gram154_left.bind (run row12112Orientation.signs 20 0x92769285768395628652659882969286956286329271829672838632713282968673726386326532) = box12112_21_gram155_run0 :=
  box12112_21_gram155_run0_eq

def box12112_21_gram155 : Tree 12 := .close 20 0x92769285768395628652659882969286956286329271829672838632713282968673726386326532
private theorem box12112_21_gram155_checked : box12112_21_gram155.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram154_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram155_run (by decide +kernel)

private def box12112_21_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram154_right.bind (run row12112Orientation.signs 2 0x86736130))).map Grid.toRows)
private def box12112_21_gram156_run0 : Option (Grid 12) := box12112_21_gram156_run0Rows.map Grid.ofRows
private theorem box12112_21_gram156_run0_eq : (box12112_21_gram154_right.bind (run row12112Orientation.signs 2 0x86736130)) = box12112_21_gram156_run0 := by decide +kernel

private theorem box12112_21_gram156_run : box12112_21_gram154_right.bind (run row12112Orientation.signs 2 0x86736130) = box12112_21_gram156_run0 :=
  box12112_21_gram156_run0_eq

private def box12112_21_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram156_run0 0 0 2 8 (-139263774643869) false).map Grid.toRows)
private def box12112_21_gram156_left : Option (Grid 12) := box12112_21_gram156_leftRows.map Grid.ofRows
private theorem box12112_21_gram156_left_eq : splitChild? row12112Orientation.signs box12112_21_gram156_run0 0 0 2 8 (-139263774643869) false = box12112_21_gram156_left := by decide +kernel

private def box12112_21_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram156_run0 0 0 2 8 (-139263774643869) true).map Grid.toRows)
private def box12112_21_gram156_right : Option (Grid 12) := box12112_21_gram156_rightRows.map Grid.ofRows
private theorem box12112_21_gram156_right_eq : splitChild? row12112Orientation.signs box12112_21_gram156_run0 0 0 2 8 (-139263774643869) true = box12112_21_gram156_right := by decide +kernel

private def box12112_21_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram156_left.bind (run row12112Orientation.signs 3 0x803282968632))).map Grid.toRows)
private def box12112_21_gram157_run0 : Option (Grid 12) := box12112_21_gram157_run0Rows.map Grid.ofRows
private theorem box12112_21_gram157_run0_eq : (box12112_21_gram156_left.bind (run row12112Orientation.signs 3 0x803282968632)) = box12112_21_gram157_run0 := by decide +kernel

private theorem box12112_21_gram157_run : box12112_21_gram156_left.bind (run row12112Orientation.signs 3 0x803282968632) = box12112_21_gram157_run0 :=
  box12112_21_gram157_run0_eq

def box12112_21_gram157 : Tree 12 := .close 3 0x803282968632
private theorem box12112_21_gram157_checked : box12112_21_gram157.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram156_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram157_run (by decide +kernel)

private theorem box12112_21_gram158_run : box12112_21_gram156_right.bind (run row12112Orientation.signs 0 0x0) = box12112_21_gram156_right :=
  run_from_zero row12112Orientation.signs 0 box12112_21_gram156_right

private def box12112_21_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram156_right 0 0 2 3 (64579533259247) false).map Grid.toRows)
private def box12112_21_gram158_left : Option (Grid 12) := box12112_21_gram158_leftRows.map Grid.ofRows
private theorem box12112_21_gram158_left_eq : splitChild? row12112Orientation.signs box12112_21_gram156_right 0 0 2 3 (64579533259247) false = box12112_21_gram158_left := by decide +kernel

private def box12112_21_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram156_right 0 0 2 3 (64579533259247) true).map Grid.toRows)
private def box12112_21_gram158_right : Option (Grid 12) := box12112_21_gram158_rightRows.map Grid.ofRows
private theorem box12112_21_gram158_right_eq : splitChild? row12112Orientation.signs box12112_21_gram156_right 0 0 2 3 (64579533259247) true = box12112_21_gram158_right := by decide +kernel

private def box12112_21_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram158_left.bind (run row12112Orientation.signs 4 0x9271728381322130))).map Grid.toRows)
private def box12112_21_gram159_run0 : Option (Grid 12) := box12112_21_gram159_run0Rows.map Grid.ofRows
private theorem box12112_21_gram159_run0_eq : (box12112_21_gram158_left.bind (run row12112Orientation.signs 4 0x9271728381322130)) = box12112_21_gram159_run0 := by decide +kernel

private theorem box12112_21_gram159_run : box12112_21_gram158_left.bind (run row12112Orientation.signs 4 0x9271728381322130) = box12112_21_gram159_run0 :=
  box12112_21_gram159_run0_eq

private def box12112_21_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram159_run0 0 0 3 6 (-41322778275606) false).map Grid.toRows)
private def box12112_21_gram159_left : Option (Grid 12) := box12112_21_gram159_leftRows.map Grid.ofRows
private theorem box12112_21_gram159_left_eq : splitChild? row12112Orientation.signs box12112_21_gram159_run0 0 0 3 6 (-41322778275606) false = box12112_21_gram159_left := by decide +kernel

private def box12112_21_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram159_run0 0 0 3 6 (-41322778275606) true).map Grid.toRows)
private def box12112_21_gram159_right : Option (Grid 12) := box12112_21_gram159_rightRows.map Grid.ofRows
private theorem box12112_21_gram159_right_eq : splitChild? row12112Orientation.signs box12112_21_gram159_run0 0 0 3 6 (-41322778275606) true = box12112_21_gram159_right := by decide +kernel

private def box12112_21_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram159_left.bind (run row12112Orientation.signs 8 0x82968632829692868673926393628632))).map Grid.toRows)
private def box12112_21_gram160_run0 : Option (Grid 12) := box12112_21_gram160_run0Rows.map Grid.ofRows
private theorem box12112_21_gram160_run0_eq : (box12112_21_gram159_left.bind (run row12112Orientation.signs 8 0x82968632829692868673926393628632)) = box12112_21_gram160_run0 := by decide +kernel

private theorem box12112_21_gram160_run : box12112_21_gram159_left.bind (run row12112Orientation.signs 8 0x82968632829692868673926393628632) = box12112_21_gram160_run0 :=
  box12112_21_gram160_run0_eq

def box12112_21_gram160 : Tree 12 := .close 8 0x82968632829692868673926393628632
private theorem box12112_21_gram160_checked : box12112_21_gram160.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram159_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram160_run (by decide +kernel)

private def box12112_21_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram159_right.bind (run row12112Orientation.signs 10 0x9271713291838673726393629062653261326032))).map Grid.toRows)
private def box12112_21_gram161_run0 : Option (Grid 12) := box12112_21_gram161_run0Rows.map Grid.ofRows
private theorem box12112_21_gram161_run0_eq : (box12112_21_gram159_right.bind (run row12112Orientation.signs 10 0x9271713291838673726393629062653261326032)) = box12112_21_gram161_run0 := by decide +kernel

private theorem box12112_21_gram161_run : box12112_21_gram159_right.bind (run row12112Orientation.signs 10 0x9271713291838673726393629062653261326032) = box12112_21_gram161_run0 :=
  box12112_21_gram161_run0_eq

private def box12112_21_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram161_run0 0 0 2 8 (-127832457398718) false).map Grid.toRows)
private def box12112_21_gram161_left : Option (Grid 12) := box12112_21_gram161_leftRows.map Grid.ofRows
private theorem box12112_21_gram161_left_eq : splitChild? row12112Orientation.signs box12112_21_gram161_run0 0 0 2 8 (-127832457398718) false = box12112_21_gram161_left := by decide +kernel

private def box12112_21_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram161_run0 0 0 2 8 (-127832457398718) true).map Grid.toRows)
private def box12112_21_gram161_right : Option (Grid 12) := box12112_21_gram161_rightRows.map Grid.ofRows
private theorem box12112_21_gram161_right_eq : splitChild? row12112Orientation.signs box12112_21_gram161_run0 0 0 2 8 (-127832457398718) true = box12112_21_gram161_right := by decide +kernel

private def box12112_21_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram161_left.bind (run row12112Orientation.signs 11 0x92869285869295628632927182967296928676838632))).map Grid.toRows)
private def box12112_21_gram162_run0 : Option (Grid 12) := box12112_21_gram162_run0Rows.map Grid.ofRows
private theorem box12112_21_gram162_run0_eq : (box12112_21_gram161_left.bind (run row12112Orientation.signs 11 0x92869285869295628632927182967296928676838632)) = box12112_21_gram162_run0 := by decide +kernel

private theorem box12112_21_gram162_run : box12112_21_gram161_left.bind (run row12112Orientation.signs 11 0x92869285869295628632927182967296928676838632) = box12112_21_gram162_run0 :=
  box12112_21_gram162_run0_eq

def box12112_21_gram162 : Tree 12 := .close 11 0x92869285869295628632927182967296928676838632
private theorem box12112_21_gram162_checked : box12112_21_gram162.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram161_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram162_run (by decide +kernel)

private def box12112_21_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram161_right.bind (run row12112Orientation.signs 32 0x842184904290429681969286908640866194648380328491439192719071869090869065918380638692958293628132927190719286816386327132703272839183508286528132))).map Grid.toRows)
private def box12112_21_gram163_run0 : Option (Grid 12) := box12112_21_gram163_run0Rows.map Grid.ofRows
private theorem box12112_21_gram163_run0_eq : (box12112_21_gram161_right.bind (run row12112Orientation.signs 32 0x842184904290429681969286908640866194648380328491439192719071869090869065918380638692958293628132927190719286816386327132703272839183508286528132)) = box12112_21_gram163_run0 := by decide +kernel

private def box12112_21_gram163_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram163_run0.bind (run row12112Orientation.signs 4 0x8421849042904296))).map Grid.toRows)
private def box12112_21_gram163_run32 : Option (Grid 12) := box12112_21_gram163_run32Rows.map Grid.ofRows
private theorem box12112_21_gram163_run32_eq : (box12112_21_gram163_run0.bind (run row12112Orientation.signs 4 0x8421849042904296)) = box12112_21_gram163_run32 := by decide +kernel

private theorem box12112_21_gram163_run : box12112_21_gram161_right.bind (run row12112Orientation.signs 36 0x842184904290429681969286908640866194648380328491439192719071869090869065918380638692958293628132927190719286816386327132703272839183508286528132) = box12112_21_gram163_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0x842184904290429681969286908640866194648380328491439192719071869090869065918380638692958293628132927190719286816386327132703272839183508286528132 box12112_21_gram163_run0_eq (box12112_21_gram163_run32_eq)

def box12112_21_gram163 : Tree 12 := .close 36 0x842184904290429681969286908640866194648380328491439192719071869090869065918380638692958293628132927190719286816386327132703272839183508286528132
private theorem box12112_21_gram163_checked : box12112_21_gram163.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram161_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram163_run (by decide +kernel)

def box12112_21_gram161 : Tree 12 := .split 10 0x9271713291838673726393629062653261326032 2 8 (-127832457398718) box12112_21_gram162 box12112_21_gram163
private theorem box12112_21_gram161_checked : box12112_21_gram161.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram159_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram161_run box12112_21_gram161_left_eq box12112_21_gram161_right_eq box12112_21_gram162_checked box12112_21_gram163_checked

def box12112_21_gram159 : Tree 12 := .split 4 0x9271728381322130 3 6 (-41322778275606) box12112_21_gram160 box12112_21_gram161
private theorem box12112_21_gram159_checked : box12112_21_gram159.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram158_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram159_run box12112_21_gram159_left_eq box12112_21_gram159_right_eq box12112_21_gram160_checked box12112_21_gram161_checked

private def box12112_21_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram158_right.bind (run row12112Orientation.signs 7 0x9862863282969286863292712130))).map Grid.toRows)
private def box12112_21_gram164_run0 : Option (Grid 12) := box12112_21_gram164_run0Rows.map Grid.ofRows
private theorem box12112_21_gram164_run0_eq : (box12112_21_gram158_right.bind (run row12112Orientation.signs 7 0x9862863282969286863292712130)) = box12112_21_gram164_run0 := by decide +kernel

private theorem box12112_21_gram164_run : box12112_21_gram158_right.bind (run row12112Orientation.signs 7 0x9862863282969286863292712130) = box12112_21_gram164_run0 :=
  box12112_21_gram164_run0_eq

def box12112_21_gram164 : Tree 12 := .close 7 0x9862863282969286863292712130
private theorem box12112_21_gram164_checked : box12112_21_gram164.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram158_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram164_run (by decide +kernel)

def box12112_21_gram158 : Tree 12 := .split 0 0x0 2 3 (64579533259247) box12112_21_gram159 box12112_21_gram164
private theorem box12112_21_gram158_checked : box12112_21_gram158.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram156_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram158_run box12112_21_gram158_left_eq box12112_21_gram158_right_eq box12112_21_gram159_checked box12112_21_gram164_checked

def box12112_21_gram156 : Tree 12 := .split 2 0x86736130 2 8 (-139263774643869) box12112_21_gram157 box12112_21_gram158
private theorem box12112_21_gram156_checked : box12112_21_gram156.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram154_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram156_run box12112_21_gram156_left_eq box12112_21_gram156_right_eq box12112_21_gram157_checked box12112_21_gram158_checked

def box12112_21_gram154 : Tree 12 := .split 6 0x927191727283726360322130 3 6 (-53188228579910) box12112_21_gram155 box12112_21_gram156
theorem box12112_21_gram154_checked : box12112_21_gram154.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram92_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram154_run box12112_21_gram154_left_eq box12112_21_gram154_right_eq box12112_21_gram155_checked box12112_21_gram156_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
