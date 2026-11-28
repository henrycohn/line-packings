module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.Bounds

/-! # Gram checks for row 12112 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_22_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram90_right.bind (run row12112Orientation.signs 6 0x927191727283726360322130))).map Grid.toRows)
private def box12112_22_gram158_run0 : Option (Grid 12) := box12112_22_gram158_run0Rows.map Grid.ofRows
private theorem box12112_22_gram158_run0_eq : (box12112_22_gram90_right.bind (run row12112Orientation.signs 6 0x927191727283726360322130)) = box12112_22_gram158_run0 := by decide +kernel

private theorem box12112_22_gram158_run : box12112_22_gram90_right.bind (run row12112Orientation.signs 6 0x927191727283726360322130) = box12112_22_gram158_run0 :=
  box12112_22_gram158_run0_eq

private def box12112_22_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram158_run0 0 0 3 6 (-52682235074837) false).map Grid.toRows)
private def box12112_22_gram158_left : Option (Grid 12) := box12112_22_gram158_leftRows.map Grid.ofRows
private theorem box12112_22_gram158_left_eq : splitChild? row12112Orientation.signs box12112_22_gram158_run0 0 0 3 6 (-52682235074837) false = box12112_22_gram158_left := by decide +kernel

private def box12112_22_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram158_run0 0 0 3 6 (-52682235074837) true).map Grid.toRows)
private def box12112_22_gram158_right : Option (Grid 12) := box12112_22_gram158_rightRows.map Grid.ofRows
private theorem box12112_22_gram158_right_eq : splitChild? row12112Orientation.signs box12112_22_gram158_run0 0 0 3 6 (-52682235074837) true = box12112_22_gram158_right := by decide +kernel

private def box12112_22_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram158_left.bind (run row12112Orientation.signs 21 0x927692857683728395628632659882969562863292718296917286327132829692868673726386326532))).map Grid.toRows)
private def box12112_22_gram159_run0 : Option (Grid 12) := box12112_22_gram159_run0Rows.map Grid.ofRows
private theorem box12112_22_gram159_run0_eq : (box12112_22_gram158_left.bind (run row12112Orientation.signs 21 0x927692857683728395628632659882969562863292718296917286327132829692868673726386326532)) = box12112_22_gram159_run0 := by decide +kernel

private theorem box12112_22_gram159_run : box12112_22_gram158_left.bind (run row12112Orientation.signs 21 0x927692857683728395628632659882969562863292718296917286327132829692868673726386326532) = box12112_22_gram159_run0 :=
  box12112_22_gram159_run0_eq

def box12112_22_gram159 : Tree 12 := .close 21 0x927692857683728395628632659882969562863292718296917286327132829692868673726386326532
private theorem box12112_22_gram159_checked : box12112_22_gram159.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram158_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram159_run (by decide +kernel)

private def box12112_22_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram158_right.bind (run row12112Orientation.signs 2 0x86736130))).map Grid.toRows)
private def box12112_22_gram160_run0 : Option (Grid 12) := box12112_22_gram160_run0Rows.map Grid.ofRows
private theorem box12112_22_gram160_run0_eq : (box12112_22_gram158_right.bind (run row12112Orientation.signs 2 0x86736130)) = box12112_22_gram160_run0 := by decide +kernel

private theorem box12112_22_gram160_run : box12112_22_gram158_right.bind (run row12112Orientation.signs 2 0x86736130) = box12112_22_gram160_run0 :=
  box12112_22_gram160_run0_eq

private def box12112_22_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram160_run0 0 0 2 8 (-139570562953560) false).map Grid.toRows)
private def box12112_22_gram160_left : Option (Grid 12) := box12112_22_gram160_leftRows.map Grid.ofRows
private theorem box12112_22_gram160_left_eq : splitChild? row12112Orientation.signs box12112_22_gram160_run0 0 0 2 8 (-139570562953560) false = box12112_22_gram160_left := by decide +kernel

private def box12112_22_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram160_run0 0 0 2 8 (-139570562953560) true).map Grid.toRows)
private def box12112_22_gram160_right : Option (Grid 12) := box12112_22_gram160_rightRows.map Grid.ofRows
private theorem box12112_22_gram160_right_eq : splitChild? row12112Orientation.signs box12112_22_gram160_run0 0 0 2 8 (-139570562953560) true = box12112_22_gram160_right := by decide +kernel

private def box12112_22_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram160_left.bind (run row12112Orientation.signs 3 0x803282968632))).map Grid.toRows)
private def box12112_22_gram161_run0 : Option (Grid 12) := box12112_22_gram161_run0Rows.map Grid.ofRows
private theorem box12112_22_gram161_run0_eq : (box12112_22_gram160_left.bind (run row12112Orientation.signs 3 0x803282968632)) = box12112_22_gram161_run0 := by decide +kernel

private theorem box12112_22_gram161_run : box12112_22_gram160_left.bind (run row12112Orientation.signs 3 0x803282968632) = box12112_22_gram161_run0 :=
  box12112_22_gram161_run0_eq

def box12112_22_gram161 : Tree 12 := .close 3 0x803282968632
private theorem box12112_22_gram161_checked : box12112_22_gram161.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram160_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram161_run (by decide +kernel)

private theorem box12112_22_gram162_run : box12112_22_gram160_right.bind (run row12112Orientation.signs 0 0x0) = box12112_22_gram160_right :=
  run_from_zero row12112Orientation.signs 0 box12112_22_gram160_right

private def box12112_22_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram160_right 0 0 2 3 (64717047700981) false).map Grid.toRows)
private def box12112_22_gram162_left : Option (Grid 12) := box12112_22_gram162_leftRows.map Grid.ofRows
private theorem box12112_22_gram162_left_eq : splitChild? row12112Orientation.signs box12112_22_gram160_right 0 0 2 3 (64717047700981) false = box12112_22_gram162_left := by decide +kernel

private def box12112_22_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram160_right 0 0 2 3 (64717047700981) true).map Grid.toRows)
private def box12112_22_gram162_right : Option (Grid 12) := box12112_22_gram162_rightRows.map Grid.ofRows
private theorem box12112_22_gram162_right_eq : splitChild? row12112Orientation.signs box12112_22_gram160_right 0 0 2 3 (64717047700981) true = box12112_22_gram162_right := by decide +kernel

private def box12112_22_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram162_left.bind (run row12112Orientation.signs 4 0x9271728381322130))).map Grid.toRows)
private def box12112_22_gram163_run0 : Option (Grid 12) := box12112_22_gram163_run0Rows.map Grid.ofRows
private theorem box12112_22_gram163_run0_eq : (box12112_22_gram162_left.bind (run row12112Orientation.signs 4 0x9271728381322130)) = box12112_22_gram163_run0 := by decide +kernel

private theorem box12112_22_gram163_run : box12112_22_gram162_left.bind (run row12112Orientation.signs 4 0x9271728381322130) = box12112_22_gram163_run0 :=
  box12112_22_gram163_run0_eq

private def box12112_22_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram163_run0 0 0 3 6 (-40831388204697) false).map Grid.toRows)
private def box12112_22_gram163_left : Option (Grid 12) := box12112_22_gram163_leftRows.map Grid.ofRows
private theorem box12112_22_gram163_left_eq : splitChild? row12112Orientation.signs box12112_22_gram163_run0 0 0 3 6 (-40831388204697) false = box12112_22_gram163_left := by decide +kernel

private def box12112_22_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram163_run0 0 0 3 6 (-40831388204697) true).map Grid.toRows)
private def box12112_22_gram163_right : Option (Grid 12) := box12112_22_gram163_rightRows.map Grid.ofRows
private theorem box12112_22_gram163_right_eq : splitChild? row12112Orientation.signs box12112_22_gram163_run0 0 0 3 6 (-40831388204697) true = box12112_22_gram163_right := by decide +kernel

private def box12112_22_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram163_left.bind (run row12112Orientation.signs 8 0x82968632829692868673926393628632))).map Grid.toRows)
private def box12112_22_gram164_run0 : Option (Grid 12) := box12112_22_gram164_run0Rows.map Grid.ofRows
private theorem box12112_22_gram164_run0_eq : (box12112_22_gram163_left.bind (run row12112Orientation.signs 8 0x82968632829692868673926393628632)) = box12112_22_gram164_run0 := by decide +kernel

private theorem box12112_22_gram164_run : box12112_22_gram163_left.bind (run row12112Orientation.signs 8 0x82968632829692868673926393628632) = box12112_22_gram164_run0 :=
  box12112_22_gram164_run0_eq

def box12112_22_gram164 : Tree 12 := .close 8 0x82968632829692868673926393628632
private theorem box12112_22_gram164_checked : box12112_22_gram164.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram163_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram164_run (by decide +kernel)

private def box12112_22_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram163_right.bind (run row12112Orientation.signs 10 0x9271713291838673726393629062653261326032))).map Grid.toRows)
private def box12112_22_gram165_run0 : Option (Grid 12) := box12112_22_gram165_run0Rows.map Grid.ofRows
private theorem box12112_22_gram165_run0_eq : (box12112_22_gram163_right.bind (run row12112Orientation.signs 10 0x9271713291838673726393629062653261326032)) = box12112_22_gram165_run0 := by decide +kernel

private theorem box12112_22_gram165_run : box12112_22_gram163_right.bind (run row12112Orientation.signs 10 0x9271713291838673726393629062653261326032) = box12112_22_gram165_run0 :=
  box12112_22_gram165_run0_eq

private def box12112_22_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram165_run0 0 0 2 8 (-128168373095115) false).map Grid.toRows)
private def box12112_22_gram165_left : Option (Grid 12) := box12112_22_gram165_leftRows.map Grid.ofRows
private theorem box12112_22_gram165_left_eq : splitChild? row12112Orientation.signs box12112_22_gram165_run0 0 0 2 8 (-128168373095115) false = box12112_22_gram165_left := by decide +kernel

private def box12112_22_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram165_run0 0 0 2 8 (-128168373095115) true).map Grid.toRows)
private def box12112_22_gram165_right : Option (Grid 12) := box12112_22_gram165_rightRows.map Grid.ofRows
private theorem box12112_22_gram165_right_eq : splitChild? row12112Orientation.signs box12112_22_gram165_run0 0 0 2 8 (-128168373095115) true = box12112_22_gram165_right := by decide +kernel

private def box12112_22_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram165_left.bind (run row12112Orientation.signs 8 0x92868692863292718296928672838632))).map Grid.toRows)
private def box12112_22_gram166_run0 : Option (Grid 12) := box12112_22_gram166_run0Rows.map Grid.ofRows
private theorem box12112_22_gram166_run0_eq : (box12112_22_gram165_left.bind (run row12112Orientation.signs 8 0x92868692863292718296928672838632)) = box12112_22_gram166_run0 := by decide +kernel

private theorem box12112_22_gram166_run : box12112_22_gram165_left.bind (run row12112Orientation.signs 8 0x92868692863292718296928672838632) = box12112_22_gram166_run0 :=
  box12112_22_gram166_run0_eq

def box12112_22_gram166 : Tree 12 := .close 8 0x92868692863292718296928672838632
private theorem box12112_22_gram166_checked : box12112_22_gram166.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram165_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram166_run (by decide +kernel)

private def box12112_22_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram165_right.bind (run row12112Orientation.signs 32 0x8421849042904296819692869086408661946483849143919271907186908196908690659183806386929582936281329271907192868163863271327032728350828652))).map Grid.toRows)
private def box12112_22_gram167_run0 : Option (Grid 12) := box12112_22_gram167_run0Rows.map Grid.ofRows
private theorem box12112_22_gram167_run0_eq : (box12112_22_gram165_right.bind (run row12112Orientation.signs 32 0x8421849042904296819692869086408661946483849143919271907186908196908690659183806386929582936281329271907192868163863271327032728350828652)) = box12112_22_gram167_run0 := by decide +kernel

private def box12112_22_gram167_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram167_run0.bind (run row12112Orientation.signs 2 0x84218490))).map Grid.toRows)
private def box12112_22_gram167_run32 : Option (Grid 12) := box12112_22_gram167_run32Rows.map Grid.ofRows
private theorem box12112_22_gram167_run32_eq : (box12112_22_gram167_run0.bind (run row12112Orientation.signs 2 0x84218490)) = box12112_22_gram167_run32 := by decide +kernel

private theorem box12112_22_gram167_run : box12112_22_gram165_right.bind (run row12112Orientation.signs 34 0x8421849042904296819692869086408661946483849143919271907186908196908690659183806386929582936281329271907192868163863271327032728350828652) = box12112_22_gram167_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0x8421849042904296819692869086408661946483849143919271907186908196908690659183806386929582936281329271907192868163863271327032728350828652 box12112_22_gram167_run0_eq (box12112_22_gram167_run32_eq)

def box12112_22_gram167 : Tree 12 := .close 34 0x8421849042904296819692869086408661946483849143919271907186908196908690659183806386929582936281329271907192868163863271327032728350828652
private theorem box12112_22_gram167_checked : box12112_22_gram167.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram165_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram167_run (by decide +kernel)

def box12112_22_gram165 : Tree 12 := .split 10 0x9271713291838673726393629062653261326032 2 8 (-128168373095115) box12112_22_gram166 box12112_22_gram167
private theorem box12112_22_gram165_checked : box12112_22_gram165.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram163_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram165_run box12112_22_gram165_left_eq box12112_22_gram165_right_eq box12112_22_gram166_checked box12112_22_gram167_checked

def box12112_22_gram163 : Tree 12 := .split 4 0x9271728381322130 3 6 (-40831388204697) box12112_22_gram164 box12112_22_gram165
private theorem box12112_22_gram163_checked : box12112_22_gram163.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram162_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram163_run box12112_22_gram163_left_eq box12112_22_gram163_right_eq box12112_22_gram164_checked box12112_22_gram165_checked

private def box12112_22_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram162_right.bind (run row12112Orientation.signs 7 0x9862863282969286863292712130))).map Grid.toRows)
private def box12112_22_gram168_run0 : Option (Grid 12) := box12112_22_gram168_run0Rows.map Grid.ofRows
private theorem box12112_22_gram168_run0_eq : (box12112_22_gram162_right.bind (run row12112Orientation.signs 7 0x9862863282969286863292712130)) = box12112_22_gram168_run0 := by decide +kernel

private theorem box12112_22_gram168_run : box12112_22_gram162_right.bind (run row12112Orientation.signs 7 0x9862863282969286863292712130) = box12112_22_gram168_run0 :=
  box12112_22_gram168_run0_eq

def box12112_22_gram168 : Tree 12 := .close 7 0x9862863282969286863292712130
private theorem box12112_22_gram168_checked : box12112_22_gram168.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram162_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram168_run (by decide +kernel)

def box12112_22_gram162 : Tree 12 := .split 0 0x0 2 3 (64717047700981) box12112_22_gram163 box12112_22_gram168
private theorem box12112_22_gram162_checked : box12112_22_gram162.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram160_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram162_run box12112_22_gram162_left_eq box12112_22_gram162_right_eq box12112_22_gram163_checked box12112_22_gram168_checked

def box12112_22_gram160 : Tree 12 := .split 2 0x86736130 2 8 (-139570562953560) box12112_22_gram161 box12112_22_gram162
private theorem box12112_22_gram160_checked : box12112_22_gram160.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram158_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram160_run box12112_22_gram160_left_eq box12112_22_gram160_right_eq box12112_22_gram161_checked box12112_22_gram162_checked

def box12112_22_gram158 : Tree 12 := .split 6 0x927191727283726360322130 3 6 (-52682235074837) box12112_22_gram159 box12112_22_gram160
theorem box12112_22_gram158_checked : box12112_22_gram158.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram90_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram158_run box12112_22_gram158_left_eq box12112_22_gram158_right_eq box12112_22_gram159_checked box12112_22_gram160_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
