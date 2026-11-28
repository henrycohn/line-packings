module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.Bounds

/-! # Gram checks for row 12112 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_23_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram90_right.bind (run row12112Orientation.signs 6 0x927191727283726360322130))).map Grid.toRows)
private def box12112_23_gram160_run0 : Option (Grid 12) := box12112_23_gram160_run0Rows.map Grid.ofRows
private theorem box12112_23_gram160_run0_eq : (box12112_23_gram90_right.bind (run row12112Orientation.signs 6 0x927191727283726360322130)) = box12112_23_gram160_run0 := by decide +kernel

private theorem box12112_23_gram160_run : box12112_23_gram90_right.bind (run row12112Orientation.signs 6 0x927191727283726360322130) = box12112_23_gram160_run0 :=
  box12112_23_gram160_run0_eq

private def box12112_23_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram160_run0 0 0 3 6 (-52174765499981) false).map Grid.toRows)
private def box12112_23_gram160_left : Option (Grid 12) := box12112_23_gram160_leftRows.map Grid.ofRows
private theorem box12112_23_gram160_left_eq : splitChild? row12112Orientation.signs box12112_23_gram160_run0 0 0 3 6 (-52174765499981) false = box12112_23_gram160_left := by decide +kernel

private def box12112_23_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram160_run0 0 0 3 6 (-52174765499981) true).map Grid.toRows)
private def box12112_23_gram160_right : Option (Grid 12) := box12112_23_gram160_rightRows.map Grid.ofRows
private theorem box12112_23_gram160_right_eq : splitChild? row12112Orientation.signs box12112_23_gram160_run0 0 0 3 6 (-52174765499981) true = box12112_23_gram160_right := by decide +kernel

private def box12112_23_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram160_left.bind (run row12112Orientation.signs 22 0x9276928576837283956286326598829695628632927182967283917286327132829692868673726386326532))).map Grid.toRows)
private def box12112_23_gram161_run0 : Option (Grid 12) := box12112_23_gram161_run0Rows.map Grid.ofRows
private theorem box12112_23_gram161_run0_eq : (box12112_23_gram160_left.bind (run row12112Orientation.signs 22 0x9276928576837283956286326598829695628632927182967283917286327132829692868673726386326532)) = box12112_23_gram161_run0 := by decide +kernel

private theorem box12112_23_gram161_run : box12112_23_gram160_left.bind (run row12112Orientation.signs 22 0x9276928576837283956286326598829695628632927182967283917286327132829692868673726386326532) = box12112_23_gram161_run0 :=
  box12112_23_gram161_run0_eq

def box12112_23_gram161 : Tree 12 := .close 22 0x9276928576837283956286326598829695628632927182967283917286327132829692868673726386326532
private theorem box12112_23_gram161_checked : box12112_23_gram161.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram160_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram161_run (by decide +kernel)

private def box12112_23_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram160_right.bind (run row12112Orientation.signs 2 0x86736130))).map Grid.toRows)
private def box12112_23_gram162_run0 : Option (Grid 12) := box12112_23_gram162_run0Rows.map Grid.ofRows
private theorem box12112_23_gram162_run0_eq : (box12112_23_gram160_right.bind (run row12112Orientation.signs 2 0x86736130)) = box12112_23_gram162_run0 := by decide +kernel

private theorem box12112_23_gram162_run : box12112_23_gram160_right.bind (run row12112Orientation.signs 2 0x86736130) = box12112_23_gram162_run0 :=
  box12112_23_gram162_run0_eq

private def box12112_23_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram162_run0 0 0 2 8 (-139582440434176) false).map Grid.toRows)
private def box12112_23_gram162_left : Option (Grid 12) := box12112_23_gram162_leftRows.map Grid.ofRows
private theorem box12112_23_gram162_left_eq : splitChild? row12112Orientation.signs box12112_23_gram162_run0 0 0 2 8 (-139582440434176) false = box12112_23_gram162_left := by decide +kernel

private def box12112_23_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram162_run0 0 0 2 8 (-139582440434176) true).map Grid.toRows)
private def box12112_23_gram162_right : Option (Grid 12) := box12112_23_gram162_rightRows.map Grid.ofRows
private theorem box12112_23_gram162_right_eq : splitChild? row12112Orientation.signs box12112_23_gram162_run0 0 0 2 8 (-139582440434176) true = box12112_23_gram162_right := by decide +kernel

private def box12112_23_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram162_left.bind (run row12112Orientation.signs 3 0x803282968632))).map Grid.toRows)
private def box12112_23_gram163_run0 : Option (Grid 12) := box12112_23_gram163_run0Rows.map Grid.ofRows
private theorem box12112_23_gram163_run0_eq : (box12112_23_gram162_left.bind (run row12112Orientation.signs 3 0x803282968632)) = box12112_23_gram163_run0 := by decide +kernel

private theorem box12112_23_gram163_run : box12112_23_gram162_left.bind (run row12112Orientation.signs 3 0x803282968632) = box12112_23_gram163_run0 :=
  box12112_23_gram163_run0_eq

def box12112_23_gram163 : Tree 12 := .close 3 0x803282968632
private theorem box12112_23_gram163_checked : box12112_23_gram163.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram162_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram163_run (by decide +kernel)

private theorem box12112_23_gram164_run : box12112_23_gram162_right.bind (run row12112Orientation.signs 0 0x0) = box12112_23_gram162_right :=
  run_from_zero row12112Orientation.signs 0 box12112_23_gram162_right

private def box12112_23_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram162_right 0 0 2 3 (64852635595347) false).map Grid.toRows)
private def box12112_23_gram164_left : Option (Grid 12) := box12112_23_gram164_leftRows.map Grid.ofRows
private theorem box12112_23_gram164_left_eq : splitChild? row12112Orientation.signs box12112_23_gram162_right 0 0 2 3 (64852635595347) false = box12112_23_gram164_left := by decide +kernel

private def box12112_23_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram162_right 0 0 2 3 (64852635595347) true).map Grid.toRows)
private def box12112_23_gram164_right : Option (Grid 12) := box12112_23_gram164_rightRows.map Grid.ofRows
private theorem box12112_23_gram164_right_eq : splitChild? row12112Orientation.signs box12112_23_gram162_right 0 0 2 3 (64852635595347) true = box12112_23_gram164_right := by decide +kernel

private def box12112_23_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram164_left.bind (run row12112Orientation.signs 4 0x9271728381322130))).map Grid.toRows)
private def box12112_23_gram165_run0 : Option (Grid 12) := box12112_23_gram165_run0Rows.map Grid.ofRows
private theorem box12112_23_gram165_run0_eq : (box12112_23_gram164_left.bind (run row12112Orientation.signs 4 0x9271728381322130)) = box12112_23_gram165_run0 := by decide +kernel

private theorem box12112_23_gram165_run : box12112_23_gram164_left.bind (run row12112Orientation.signs 4 0x9271728381322130) = box12112_23_gram165_run0 :=
  box12112_23_gram165_run0_eq

private def box12112_23_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram165_run0 0 0 3 6 (-40338589158086) false).map Grid.toRows)
private def box12112_23_gram165_left : Option (Grid 12) := box12112_23_gram165_leftRows.map Grid.ofRows
private theorem box12112_23_gram165_left_eq : splitChild? row12112Orientation.signs box12112_23_gram165_run0 0 0 3 6 (-40338589158086) false = box12112_23_gram165_left := by decide +kernel

private def box12112_23_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram165_run0 0 0 3 6 (-40338589158086) true).map Grid.toRows)
private def box12112_23_gram165_right : Option (Grid 12) := box12112_23_gram165_rightRows.map Grid.ofRows
private theorem box12112_23_gram165_right_eq : splitChild? row12112Orientation.signs box12112_23_gram165_run0 0 0 3 6 (-40338589158086) true = box12112_23_gram165_right := by decide +kernel

private def box12112_23_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram165_left.bind (run row12112Orientation.signs 8 0x82968632829692868673926393628632))).map Grid.toRows)
private def box12112_23_gram166_run0 : Option (Grid 12) := box12112_23_gram166_run0Rows.map Grid.ofRows
private theorem box12112_23_gram166_run0_eq : (box12112_23_gram165_left.bind (run row12112Orientation.signs 8 0x82968632829692868673926393628632)) = box12112_23_gram166_run0 := by decide +kernel

private theorem box12112_23_gram166_run : box12112_23_gram165_left.bind (run row12112Orientation.signs 8 0x82968632829692868673926393628632) = box12112_23_gram166_run0 :=
  box12112_23_gram166_run0_eq

def box12112_23_gram166 : Tree 12 := .close 8 0x82968632829692868673926393628632
private theorem box12112_23_gram166_checked : box12112_23_gram166.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram165_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram166_run (by decide +kernel)

private def box12112_23_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram165_right.bind (run row12112Orientation.signs 9 0x927171329183726393629062653261326032))).map Grid.toRows)
private def box12112_23_gram167_run0 : Option (Grid 12) := box12112_23_gram167_run0Rows.map Grid.ofRows
private theorem box12112_23_gram167_run0_eq : (box12112_23_gram165_right.bind (run row12112Orientation.signs 9 0x927171329183726393629062653261326032)) = box12112_23_gram167_run0 := by decide +kernel

private theorem box12112_23_gram167_run : box12112_23_gram165_right.bind (run row12112Orientation.signs 9 0x927171329183726393629062653261326032) = box12112_23_gram167_run0 :=
  box12112_23_gram167_run0_eq

private def box12112_23_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram167_run0 0 0 2 8 (-128356954598131) false).map Grid.toRows)
private def box12112_23_gram167_left : Option (Grid 12) := box12112_23_gram167_leftRows.map Grid.ofRows
private theorem box12112_23_gram167_left_eq : splitChild? row12112Orientation.signs box12112_23_gram167_run0 0 0 2 8 (-128356954598131) false = box12112_23_gram167_left := by decide +kernel

private def box12112_23_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram167_run0 0 0 2 8 (-128356954598131) true).map Grid.toRows)
private def box12112_23_gram167_right : Option (Grid 12) := box12112_23_gram167_rightRows.map Grid.ofRows
private theorem box12112_23_gram167_right_eq : splitChild? row12112Orientation.signs box12112_23_gram167_run0 0 0 2 8 (-128356954598131) true = box12112_23_gram167_right := by decide +kernel

private def box12112_23_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram167_left.bind (run row12112Orientation.signs 12 0x928692858692956286329271829692867283918386328132))).map Grid.toRows)
private def box12112_23_gram168_run0 : Option (Grid 12) := box12112_23_gram168_run0Rows.map Grid.ofRows
private theorem box12112_23_gram168_run0_eq : (box12112_23_gram167_left.bind (run row12112Orientation.signs 12 0x928692858692956286329271829692867283918386328132)) = box12112_23_gram168_run0 := by decide +kernel

private theorem box12112_23_gram168_run : box12112_23_gram167_left.bind (run row12112Orientation.signs 12 0x928692858692956286329271829692867283918386328132) = box12112_23_gram168_run0 :=
  box12112_23_gram168_run0_eq

def box12112_23_gram168 : Tree 12 := .close 12 0x928692858692956286329271829692867283918386328132
private theorem box12112_23_gram168_checked : box12112_23_gram168.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram167_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram168_run (by decide +kernel)

private def box12112_23_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram167_right.bind (run row12112Orientation.signs 32 0x84218490429042968196928691869086648380638491439192719071869061988196908690659183806386929582936281329271907192868163863271327032728350828652))).map Grid.toRows)
private def box12112_23_gram169_run0 : Option (Grid 12) := box12112_23_gram169_run0Rows.map Grid.ofRows
private theorem box12112_23_gram169_run0_eq : (box12112_23_gram167_right.bind (run row12112Orientation.signs 32 0x84218490429042968196928691869086648380638491439192719071869061988196908690659183806386929582936281329271907192868163863271327032728350828652)) = box12112_23_gram169_run0 := by decide +kernel

private def box12112_23_gram169_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram169_run0.bind (run row12112Orientation.signs 3 0x842184904290))).map Grid.toRows)
private def box12112_23_gram169_run32 : Option (Grid 12) := box12112_23_gram169_run32Rows.map Grid.ofRows
private theorem box12112_23_gram169_run32_eq : (box12112_23_gram169_run0.bind (run row12112Orientation.signs 3 0x842184904290)) = box12112_23_gram169_run32 := by decide +kernel

private theorem box12112_23_gram169_run : box12112_23_gram167_right.bind (run row12112Orientation.signs 35 0x84218490429042968196928691869086648380638491439192719071869061988196908690659183806386929582936281329271907192868163863271327032728350828652) = box12112_23_gram169_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0x84218490429042968196928691869086648380638491439192719071869061988196908690659183806386929582936281329271907192868163863271327032728350828652 box12112_23_gram169_run0_eq (box12112_23_gram169_run32_eq)

def box12112_23_gram169 : Tree 12 := .close 35 0x84218490429042968196928691869086648380638491439192719071869061988196908690659183806386929582936281329271907192868163863271327032728350828652
private theorem box12112_23_gram169_checked : box12112_23_gram169.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram167_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram169_run (by decide +kernel)

def box12112_23_gram167 : Tree 12 := .split 9 0x927171329183726393629062653261326032 2 8 (-128356954598131) box12112_23_gram168 box12112_23_gram169
private theorem box12112_23_gram167_checked : box12112_23_gram167.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram165_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram167_run box12112_23_gram167_left_eq box12112_23_gram167_right_eq box12112_23_gram168_checked box12112_23_gram169_checked

def box12112_23_gram165 : Tree 12 := .split 4 0x9271728381322130 3 6 (-40338589158086) box12112_23_gram166 box12112_23_gram167
private theorem box12112_23_gram165_checked : box12112_23_gram165.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram164_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram165_run box12112_23_gram165_left_eq box12112_23_gram165_right_eq box12112_23_gram166_checked box12112_23_gram167_checked

private def box12112_23_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram164_right.bind (run row12112Orientation.signs 7 0x9862863282969286863292712130))).map Grid.toRows)
private def box12112_23_gram170_run0 : Option (Grid 12) := box12112_23_gram170_run0Rows.map Grid.ofRows
private theorem box12112_23_gram170_run0_eq : (box12112_23_gram164_right.bind (run row12112Orientation.signs 7 0x9862863282969286863292712130)) = box12112_23_gram170_run0 := by decide +kernel

private theorem box12112_23_gram170_run : box12112_23_gram164_right.bind (run row12112Orientation.signs 7 0x9862863282969286863292712130) = box12112_23_gram170_run0 :=
  box12112_23_gram170_run0_eq

def box12112_23_gram170 : Tree 12 := .close 7 0x9862863282969286863292712130
private theorem box12112_23_gram170_checked : box12112_23_gram170.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram164_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram170_run (by decide +kernel)

def box12112_23_gram164 : Tree 12 := .split 0 0x0 2 3 (64852635595347) box12112_23_gram165 box12112_23_gram170
private theorem box12112_23_gram164_checked : box12112_23_gram164.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram162_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram164_run box12112_23_gram164_left_eq box12112_23_gram164_right_eq box12112_23_gram165_checked box12112_23_gram170_checked

def box12112_23_gram162 : Tree 12 := .split 2 0x86736130 2 8 (-139582440434176) box12112_23_gram163 box12112_23_gram164
private theorem box12112_23_gram162_checked : box12112_23_gram162.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram160_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram162_run box12112_23_gram162_left_eq box12112_23_gram162_right_eq box12112_23_gram163_checked box12112_23_gram164_checked

def box12112_23_gram160 : Tree 12 := .split 6 0x927191727283726360322130 3 6 (-52174765499981) box12112_23_gram161 box12112_23_gram162
theorem box12112_23_gram160_checked : box12112_23_gram160.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram90_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram160_run box12112_23_gram160_left_eq box12112_23_gram160_right_eq box12112_23_gram161_checked box12112_23_gram162_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
