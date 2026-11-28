module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box18.Bounds

/-! # Gram checks for row 12112 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_18_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram183_right.bind (run row12112Orientation.signs 2 0x72832130))).map Grid.toRows)
private def box12112_18_gram247_run0 : Option (Grid 12) := box12112_18_gram247_run0Rows.map Grid.ofRows
private theorem box12112_18_gram247_run0_eq : (box12112_18_gram183_right.bind (run row12112Orientation.signs 2 0x72832130)) = box12112_18_gram247_run0 := by decide +kernel

private theorem box12112_18_gram247_run : box12112_18_gram183_right.bind (run row12112Orientation.signs 2 0x72832130) = box12112_18_gram247_run0 :=
  box12112_18_gram247_run0_eq

private def box12112_18_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram247_run0 0 0 3 6 (-7061931244108) false).map Grid.toRows)
private def box12112_18_gram247_left : Option (Grid 12) := box12112_18_gram247_leftRows.map Grid.ofRows
private theorem box12112_18_gram247_left_eq : splitChild? row12112Orientation.signs box12112_18_gram247_run0 0 0 3 6 (-7061931244108) false = box12112_18_gram247_left := by decide +kernel

private def box12112_18_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram247_run0 0 0 3 6 (-7061931244108) true).map Grid.toRows)
private def box12112_18_gram247_right : Option (Grid 12) := box12112_18_gram247_rightRows.map Grid.ofRows
private theorem box12112_18_gram247_right_eq : splitChild? row12112Orientation.signs box12112_18_gram247_run0 0 0 3 6 (-7061931244108) true = box12112_18_gram247_right := by decide +kernel

private def box12112_18_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram247_left.bind (run row12112Orientation.signs 7 0x5132512086737263506365326032))).map Grid.toRows)
private def box12112_18_gram248_run0 : Option (Grid 12) := box12112_18_gram248_run0Rows.map Grid.ofRows
private theorem box12112_18_gram248_run0_eq : (box12112_18_gram247_left.bind (run row12112Orientation.signs 7 0x5132512086737263506365326032)) = box12112_18_gram248_run0 := by decide +kernel

private theorem box12112_18_gram248_run : box12112_18_gram247_left.bind (run row12112Orientation.signs 7 0x5132512086737263506365326032) = box12112_18_gram248_run0 :=
  box12112_18_gram248_run0_eq

private def box12112_18_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram248_run0 0 0 2 8 (-138304980232202) false).map Grid.toRows)
private def box12112_18_gram248_left : Option (Grid 12) := box12112_18_gram248_leftRows.map Grid.ofRows
private theorem box12112_18_gram248_left_eq : splitChild? row12112Orientation.signs box12112_18_gram248_run0 0 0 2 8 (-138304980232202) false = box12112_18_gram248_left := by decide +kernel

private def box12112_18_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram248_run0 0 0 2 8 (-138304980232202) true).map Grid.toRows)
private def box12112_18_gram248_right : Option (Grid 12) := box12112_18_gram248_rightRows.map Grid.ofRows
private theorem box12112_18_gram248_right_eq : splitChild? row12112Orientation.signs box12112_18_gram248_run0 0 0 2 8 (-138304980232202) true = box12112_18_gram248_right := by decide +kernel

private def box12112_18_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram248_left.bind (run row12112Orientation.signs 17 0x80328296928686328296863282969271728591839362927175219286728386328132))).map Grid.toRows)
private def box12112_18_gram249_run0 : Option (Grid 12) := box12112_18_gram249_run0Rows.map Grid.ofRows
private theorem box12112_18_gram249_run0_eq : (box12112_18_gram248_left.bind (run row12112Orientation.signs 17 0x80328296928686328296863282969271728591839362927175219286728386328132)) = box12112_18_gram249_run0 := by decide +kernel

private theorem box12112_18_gram249_run : box12112_18_gram248_left.bind (run row12112Orientation.signs 17 0x80328296928686328296863282969271728591839362927175219286728386328132) = box12112_18_gram249_run0 :=
  box12112_18_gram249_run0_eq

def box12112_18_gram249 : Tree 12 := .close 17 0x80328296928686328296863282969271728591839362927175219286728386328132
private theorem box12112_18_gram249_checked : box12112_18_gram249.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram248_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram249_run (by decide +kernel)

private theorem box12112_18_gram250_run : box12112_18_gram248_right.bind (run row12112Orientation.signs 0 0x0) = box12112_18_gram248_right :=
  run_from_zero row12112Orientation.signs 0 box12112_18_gram248_right

private def box12112_18_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram248_right 0 0 2 3 (64156054037244) false).map Grid.toRows)
private def box12112_18_gram250_left : Option (Grid 12) := box12112_18_gram250_leftRows.map Grid.ofRows
private theorem box12112_18_gram250_left_eq : splitChild? row12112Orientation.signs box12112_18_gram248_right 0 0 2 3 (64156054037244) false = box12112_18_gram250_left := by decide +kernel

private def box12112_18_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram248_right 0 0 2 3 (64156054037244) true).map Grid.toRows)
private def box12112_18_gram250_right : Option (Grid 12) := box12112_18_gram250_rightRows.map Grid.ofRows
private theorem box12112_18_gram250_right_eq : splitChild? row12112Orientation.signs box12112_18_gram248_right 0 0 2 3 (64156054037244) true = box12112_18_gram250_right := by decide +kernel

private def box12112_18_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram250_left.bind (run row12112Orientation.signs 7 0x8652815265325132503292712130))).map Grid.toRows)
private def box12112_18_gram251_run0 : Option (Grid 12) := box12112_18_gram251_run0Rows.map Grid.ofRows
private theorem box12112_18_gram251_run0_eq : (box12112_18_gram250_left.bind (run row12112Orientation.signs 7 0x8652815265325132503292712130)) = box12112_18_gram251_run0 := by decide +kernel

private theorem box12112_18_gram251_run : box12112_18_gram250_left.bind (run row12112Orientation.signs 7 0x8652815265325132503292712130) = box12112_18_gram251_run0 :=
  box12112_18_gram251_run0_eq

private def box12112_18_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram251_run0 0 0 3 6 (-18970789882913) false).map Grid.toRows)
private def box12112_18_gram251_left : Option (Grid 12) := box12112_18_gram251_leftRows.map Grid.ofRows
private theorem box12112_18_gram251_left_eq : splitChild? row12112Orientation.signs box12112_18_gram251_run0 0 0 3 6 (-18970789882913) false = box12112_18_gram251_left := by decide +kernel

private def box12112_18_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram251_run0 0 0 3 6 (-18970789882913) true).map Grid.toRows)
private def box12112_18_gram251_right : Option (Grid 12) := box12112_18_gram251_rightRows.map Grid.ofRows
private theorem box12112_18_gram251_right_eq : splitChild? row12112Orientation.signs box12112_18_gram251_run0 0 0 3 6 (-18970789882913) true = box12112_18_gram251_right := by decide +kernel

private def box12112_18_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram251_left.bind (run row12112Orientation.signs 7 0xb165726393629062653261326032))).map Grid.toRows)
private def box12112_18_gram252_run0 : Option (Grid 12) := box12112_18_gram252_run0Rows.map Grid.ofRows
private theorem box12112_18_gram252_run0_eq : (box12112_18_gram251_left.bind (run row12112Orientation.signs 7 0xb165726393629062653261326032)) = box12112_18_gram252_run0 := by decide +kernel

private theorem box12112_18_gram252_run : box12112_18_gram251_left.bind (run row12112Orientation.signs 7 0xb165726393629062653261326032) = box12112_18_gram252_run0 :=
  box12112_18_gram252_run0_eq

private def box12112_18_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram252_run0 0 0 2 8 (-126806222895173) false).map Grid.toRows)
private def box12112_18_gram252_left : Option (Grid 12) := box12112_18_gram252_leftRows.map Grid.ofRows
private theorem box12112_18_gram252_left_eq : splitChild? row12112Orientation.signs box12112_18_gram252_run0 0 0 2 8 (-126806222895173) false = box12112_18_gram252_left := by decide +kernel

private def box12112_18_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram252_run0 0 0 2 8 (-126806222895173) true).map Grid.toRows)
private def box12112_18_gram252_right : Option (Grid 12) := box12112_18_gram252_rightRows.map Grid.ofRows
private theorem box12112_18_gram252_right_eq : splitChild? row12112Orientation.signs box12112_18_gram252_run0 0 0 2 8 (-126806222895173) true = box12112_18_gram252_right := by decide +kernel

private def box12112_18_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram252_left.bind (run row12112Orientation.signs 32 0x61b7b176b1a576837183b563816351636582b172869061986098829692869086b376b2767683816380639271907186909065958295627132927190717285753271327285a1949183706393627521928676837283718350828152805286328132))).map Grid.toRows)
private def box12112_18_gram253_run0 : Option (Grid 12) := box12112_18_gram253_run0Rows.map Grid.ofRows
private theorem box12112_18_gram253_run0_eq : (box12112_18_gram252_left.bind (run row12112Orientation.signs 32 0x61b7b176b1a576837183b563816351636582b172869061986098829692869086b376b2767683816380639271907186909065958295627132927190717285753271327285a1949183706393627521928676837283718350828152805286328132)) = box12112_18_gram253_run0 := by decide +kernel

private def box12112_18_gram253_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram253_run0.bind (run row12112Orientation.signs 16 0x61b7b176b1a576837183b563816351636582b172869061986098829692869086))).map Grid.toRows)
private def box12112_18_gram253_run32 : Option (Grid 12) := box12112_18_gram253_run32Rows.map Grid.ofRows
private theorem box12112_18_gram253_run32_eq : (box12112_18_gram253_run0.bind (run row12112Orientation.signs 16 0x61b7b176b1a576837183b563816351636582b172869061986098829692869086)) = box12112_18_gram253_run32 := by decide +kernel

private theorem box12112_18_gram253_run : box12112_18_gram252_left.bind (run row12112Orientation.signs 48 0x61b7b176b1a576837183b563816351636582b172869061986098829692869086b376b2767683816380639271907186909065958295627132927190717285753271327285a1949183706393627521928676837283718350828152805286328132) = box12112_18_gram253_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0x61b7b176b1a576837183b563816351636582b172869061986098829692869086b376b2767683816380639271907186909065958295627132927190717285753271327285a1949183706393627521928676837283718350828152805286328132 box12112_18_gram253_run0_eq (box12112_18_gram253_run32_eq)

def box12112_18_gram253 : Tree 12 := .close 48 0x61b7b176b1a576837183b563816351636582b172869061986098829692869086b376b2767683816380639271907186909065958295627132927190717285753271327285a1949183706393627521928676837283718350828152805286328132
private theorem box12112_18_gram253_checked : box12112_18_gram253.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram252_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram253_run (by decide +kernel)

private def box12112_18_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram252_right.bind (run row12112Orientation.signs 32 0x21b7b1a5b563b2636582b37286909086a194b26391829082b37290528032927190719286b27676838063958286327132703250329271728391835382518286528132))).map Grid.toRows)
private def box12112_18_gram254_run0 : Option (Grid 12) := box12112_18_gram254_run0Rows.map Grid.ofRows
private theorem box12112_18_gram254_run0_eq : (box12112_18_gram252_right.bind (run row12112Orientation.signs 32 0x21b7b1a5b563b2636582b37286909086a194b26391829082b37290528032927190719286b27676838063958286327132703250329271728391835382518286528132)) = box12112_18_gram254_run0 := by decide +kernel

private def box12112_18_gram254_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram254_run0.bind (run row12112Orientation.signs 1 0x21b7))).map Grid.toRows)
private def box12112_18_gram254_run32 : Option (Grid 12) := box12112_18_gram254_run32Rows.map Grid.ofRows
private theorem box12112_18_gram254_run32_eq : (box12112_18_gram254_run0.bind (run row12112Orientation.signs 1 0x21b7)) = box12112_18_gram254_run32 := by decide +kernel

private theorem box12112_18_gram254_run : box12112_18_gram252_right.bind (run row12112Orientation.signs 33 0x21b7b1a5b563b2636582b37286909086a194b26391829082b37290528032927190719286b27676838063958286327132703250329271728391835382518286528132) = box12112_18_gram254_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x21b7b1a5b563b2636582b37286909086a194b26391829082b37290528032927190719286b27676838063958286327132703250329271728391835382518286528132 box12112_18_gram254_run0_eq (box12112_18_gram254_run32_eq)

def box12112_18_gram254 : Tree 12 := .close 33 0x21b7b1a5b563b2636582b37286909086a194b26391829082b37290528032927190719286b27676838063958286327132703250329271728391835382518286528132
private theorem box12112_18_gram254_checked : box12112_18_gram254.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram252_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram254_run (by decide +kernel)

def box12112_18_gram252 : Tree 12 := .split 7 0xb165726393629062653261326032 2 8 (-126806222895173) box12112_18_gram253 box12112_18_gram254
private theorem box12112_18_gram252_checked : box12112_18_gram252.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram251_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram252_run box12112_18_gram252_left_eq box12112_18_gram252_right_eq box12112_18_gram253_checked box12112_18_gram254_checked

private def box12112_18_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram251_right.bind (run row12112Orientation.signs 4 0x9362906261326032))).map Grid.toRows)
private def box12112_18_gram255_run0 : Option (Grid 12) := box12112_18_gram255_run0Rows.map Grid.ofRows
private theorem box12112_18_gram255_run0_eq : (box12112_18_gram251_right.bind (run row12112Orientation.signs 4 0x9362906261326032)) = box12112_18_gram255_run0 := by decide +kernel

private theorem box12112_18_gram255_run : box12112_18_gram251_right.bind (run row12112Orientation.signs 4 0x9362906261326032) = box12112_18_gram255_run0 :=
  box12112_18_gram255_run0_eq

private def box12112_18_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram255_run0 0 0 2 8 (-126806222895173) false).map Grid.toRows)
private def box12112_18_gram255_left : Option (Grid 12) := box12112_18_gram255_leftRows.map Grid.ofRows
private theorem box12112_18_gram255_left_eq : splitChild? row12112Orientation.signs box12112_18_gram255_run0 0 0 2 8 (-126806222895173) false = box12112_18_gram255_left := by decide +kernel

private def box12112_18_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram255_run0 0 0 2 8 (-126806222895173) true).map Grid.toRows)
private def box12112_18_gram255_right : Option (Grid 12) := box12112_18_gram255_rightRows.map Grid.ofRows
private theorem box12112_18_gram255_right_eq : splitChild? row12112Orientation.signs box12112_18_gram255_run0 0 0 2 8 (-126806222895173) true = box12112_18_gram255_right := by decide +kernel

private def box12112_18_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram255_left.bind (run row12112Orientation.signs 11 0x71327285753272857063752176837283918386328132))).map Grid.toRows)
private def box12112_18_gram256_run0 : Option (Grid 12) := box12112_18_gram256_run0Rows.map Grid.ofRows
private theorem box12112_18_gram256_run0_eq : (box12112_18_gram255_left.bind (run row12112Orientation.signs 11 0x71327285753272857063752176837283918386328132)) = box12112_18_gram256_run0 := by decide +kernel

private theorem box12112_18_gram256_run : box12112_18_gram255_left.bind (run row12112Orientation.signs 11 0x71327285753272857063752176837283918386328132) = box12112_18_gram256_run0 :=
  box12112_18_gram256_run0_eq

private def box12112_18_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram256_run0 0 0 2 3 (57349612841355) false).map Grid.toRows)
private def box12112_18_gram256_left : Option (Grid 12) := box12112_18_gram256_leftRows.map Grid.ofRows
private theorem box12112_18_gram256_left_eq : splitChild? row12112Orientation.signs box12112_18_gram256_run0 0 0 2 3 (57349612841355) false = box12112_18_gram256_left := by decide +kernel

private def box12112_18_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram256_run0 0 0 2 3 (57349612841355) true).map Grid.toRows)
private def box12112_18_gram256_right : Option (Grid 12) := box12112_18_gram256_rightRows.map Grid.ofRows
private theorem box12112_18_gram256_right_eq : splitChild? row12112Orientation.signs box12112_18_gram256_run0 0 0 2 3 (57349612841355) true = box12112_18_gram256_right := by decide +kernel

private def box12112_18_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram256_left.bind (run row12112Orientation.signs 23 0x84918461869061988196908691839362906280528132927186909286906286528152653261325132603290712130))).map Grid.toRows)
private def box12112_18_gram257_run0 : Option (Grid 12) := box12112_18_gram257_run0Rows.map Grid.ofRows
private theorem box12112_18_gram257_run0_eq : (box12112_18_gram256_left.bind (run row12112Orientation.signs 23 0x84918461869061988196908691839362906280528132927186909286906286528152653261325132603290712130)) = box12112_18_gram257_run0 := by decide +kernel

private theorem box12112_18_gram257_run : box12112_18_gram256_left.bind (run row12112Orientation.signs 23 0x84918461869061988196908691839362906280528132927186909286906286528152653261325132603290712130) = box12112_18_gram257_run0 :=
  box12112_18_gram257_run0_eq

def box12112_18_gram257 : Tree 12 := .close 23 0x84918461869061988196908691839362906280528132927186909286906286528152653261325132603290712130
private theorem box12112_18_gram257_checked : box12112_18_gram257.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram256_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram257_run (by decide +kernel)

private def box12112_18_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram256_right.bind (run row12112Orientation.signs 7 0x8296928686528632653292712130))).map Grid.toRows)
private def box12112_18_gram258_run0 : Option (Grid 12) := box12112_18_gram258_run0Rows.map Grid.ofRows
private theorem box12112_18_gram258_run0_eq : (box12112_18_gram256_right.bind (run row12112Orientation.signs 7 0x8296928686528632653292712130)) = box12112_18_gram258_run0 := by decide +kernel

private theorem box12112_18_gram258_run : box12112_18_gram256_right.bind (run row12112Orientation.signs 7 0x8296928686528632653292712130) = box12112_18_gram258_run0 :=
  box12112_18_gram258_run0_eq

def box12112_18_gram258 : Tree 12 := .close 7 0x8296928686528632653292712130
private theorem box12112_18_gram258_checked : box12112_18_gram258.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram256_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram258_run (by decide +kernel)

def box12112_18_gram256 : Tree 12 := .split 11 0x71327285753272857063752176837283918386328132 2 3 (57349612841355) box12112_18_gram257 box12112_18_gram258
private theorem box12112_18_gram256_checked : box12112_18_gram256.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram255_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram256_run box12112_18_gram256_left_eq box12112_18_gram256_right_eq box12112_18_gram257_checked box12112_18_gram258_checked

private def box12112_18_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram255_right.bind (run row12112Orientation.signs 22 0x21b7b1a5b563b372a1949183b263b372936292719286b276b165768386326532713272835382518286528132))).map Grid.toRows)
private def box12112_18_gram259_run0 : Option (Grid 12) := box12112_18_gram259_run0Rows.map Grid.ofRows
private theorem box12112_18_gram259_run0_eq : (box12112_18_gram255_right.bind (run row12112Orientation.signs 22 0x21b7b1a5b563b372a1949183b263b372936292719286b276b165768386326532713272835382518286528132)) = box12112_18_gram259_run0 := by decide +kernel

private theorem box12112_18_gram259_run : box12112_18_gram255_right.bind (run row12112Orientation.signs 22 0x21b7b1a5b563b372a1949183b263b372936292719286b276b165768386326532713272835382518286528132) = box12112_18_gram259_run0 :=
  box12112_18_gram259_run0_eq

def box12112_18_gram259 : Tree 12 := .close 22 0x21b7b1a5b563b372a1949183b263b372936292719286b276b165768386326532713272835382518286528132
private theorem box12112_18_gram259_checked : box12112_18_gram259.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram255_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram259_run (by decide +kernel)

def box12112_18_gram255 : Tree 12 := .split 4 0x9362906261326032 2 8 (-126806222895173) box12112_18_gram256 box12112_18_gram259
private theorem box12112_18_gram255_checked : box12112_18_gram255.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram251_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram255_run box12112_18_gram255_left_eq box12112_18_gram255_right_eq box12112_18_gram256_checked box12112_18_gram259_checked

def box12112_18_gram251 : Tree 12 := .split 7 0x8652815265325132503292712130 3 6 (-18970789882913) box12112_18_gram252 box12112_18_gram255
private theorem box12112_18_gram251_checked : box12112_18_gram251.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram250_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram251_run box12112_18_gram251_left_eq box12112_18_gram251_right_eq box12112_18_gram252_checked box12112_18_gram255_checked

private def box12112_18_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram250_right.bind (run row12112Orientation.signs 10 0x9271728391837263936286328132503292712130))).map Grid.toRows)
private def box12112_18_gram260_run0 : Option (Grid 12) := box12112_18_gram260_run0Rows.map Grid.ofRows
private theorem box12112_18_gram260_run0_eq : (box12112_18_gram250_right.bind (run row12112Orientation.signs 10 0x9271728391837263936286328132503292712130)) = box12112_18_gram260_run0 := by decide +kernel

private theorem box12112_18_gram260_run : box12112_18_gram250_right.bind (run row12112Orientation.signs 10 0x9271728391837263936286328132503292712130) = box12112_18_gram260_run0 :=
  box12112_18_gram260_run0_eq

private def box12112_18_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram260_run0 0 0 3 6 (-18970789882913) false).map Grid.toRows)
private def box12112_18_gram260_left : Option (Grid 12) := box12112_18_gram260_leftRows.map Grid.ofRows
private theorem box12112_18_gram260_left_eq : splitChild? row12112Orientation.signs box12112_18_gram260_run0 0 0 3 6 (-18970789882913) false = box12112_18_gram260_left := by decide +kernel

private def box12112_18_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram260_run0 0 0 3 6 (-18970789882913) true).map Grid.toRows)
private def box12112_18_gram260_right : Option (Grid 12) := box12112_18_gram260_rightRows.map Grid.ofRows
private theorem box12112_18_gram260_right_eq : splitChild? row12112Orientation.signs box12112_18_gram260_run0 0 0 3 6 (-18970789882913) true = box12112_18_gram260_right := by decide +kernel

private def box12112_18_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram260_left.bind (run row12112Orientation.signs 14 0x92859265956395826582938293626598829692868673956286326532))).map Grid.toRows)
private def box12112_18_gram261_run0 : Option (Grid 12) := box12112_18_gram261_run0Rows.map Grid.ofRows
private theorem box12112_18_gram261_run0_eq : (box12112_18_gram260_left.bind (run row12112Orientation.signs 14 0x92859265956395826582938293626598829692868673956286326532)) = box12112_18_gram261_run0 := by decide +kernel

private theorem box12112_18_gram261_run : box12112_18_gram260_left.bind (run row12112Orientation.signs 14 0x92859265956395826582938293626598829692868673956286326532) = box12112_18_gram261_run0 :=
  box12112_18_gram261_run0_eq

def box12112_18_gram261 : Tree 12 := .close 14 0x92859265956395826582938293626598829692868673956286326532
private theorem box12112_18_gram261_checked : box12112_18_gram261.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram260_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram261_run (by decide +kernel)

private def box12112_18_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram260_right.bind (run row12112Orientation.signs 10 0x9071706395629031768391839362653261326032))).map Grid.toRows)
private def box12112_18_gram262_run0 : Option (Grid 12) := box12112_18_gram262_run0Rows.map Grid.ofRows
private theorem box12112_18_gram262_run0_eq : (box12112_18_gram260_right.bind (run row12112Orientation.signs 10 0x9071706395629031768391839362653261326032)) = box12112_18_gram262_run0 := by decide +kernel

private theorem box12112_18_gram262_run : box12112_18_gram260_right.bind (run row12112Orientation.signs 10 0x9071706395629031768391839362653261326032) = box12112_18_gram262_run0 :=
  box12112_18_gram262_run0_eq

private def box12112_18_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram262_run0 0 0 2 8 (-126806222895173) false).map Grid.toRows)
private def box12112_18_gram262_left : Option (Grid 12) := box12112_18_gram262_leftRows.map Grid.ofRows
private theorem box12112_18_gram262_left_eq : splitChild? row12112Orientation.signs box12112_18_gram262_run0 0 0 2 8 (-126806222895173) false = box12112_18_gram262_left := by decide +kernel

private def box12112_18_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram262_run0 0 0 2 8 (-126806222895173) true).map Grid.toRows)
private def box12112_18_gram262_right : Option (Grid 12) := box12112_18_gram262_rightRows.map Grid.ofRows
private theorem box12112_18_gram262_right_eq : splitChild? row12112Orientation.signs box12112_18_gram262_run0 0 0 2 8 (-126806222895173) true = box12112_18_gram262_right := by decide +kernel

private def box12112_18_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram262_left.bind (run row12112Orientation.signs 2 0x82968632))).map Grid.toRows)
private def box12112_18_gram263_run0 : Option (Grid 12) := box12112_18_gram263_run0Rows.map Grid.ofRows
private theorem box12112_18_gram263_run0_eq : (box12112_18_gram262_left.bind (run row12112Orientation.signs 2 0x82968632)) = box12112_18_gram263_run0 := by decide +kernel

private theorem box12112_18_gram263_run : box12112_18_gram262_left.bind (run row12112Orientation.signs 2 0x82968632) = box12112_18_gram263_run0 :=
  box12112_18_gram263_run0_eq

def box12112_18_gram263 : Tree 12 := .close 2 0x82968632
private theorem box12112_18_gram263_checked : box12112_18_gram263.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram262_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram263_run (by decide +kernel)

private def box12112_18_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram262_right.bind (run row12112Orientation.signs 15 0x819691868163869292716198928671838163869090659582508286528132))).map Grid.toRows)
private def box12112_18_gram264_run0 : Option (Grid 12) := box12112_18_gram264_run0Rows.map Grid.ofRows
private theorem box12112_18_gram264_run0_eq : (box12112_18_gram262_right.bind (run row12112Orientation.signs 15 0x819691868163869292716198928671838163869090659582508286528132)) = box12112_18_gram264_run0 := by decide +kernel

private theorem box12112_18_gram264_run : box12112_18_gram262_right.bind (run row12112Orientation.signs 15 0x819691868163869292716198928671838163869090659582508286528132) = box12112_18_gram264_run0 :=
  box12112_18_gram264_run0_eq

def box12112_18_gram264 : Tree 12 := .close 15 0x819691868163869292716198928671838163869090659582508286528132
private theorem box12112_18_gram264_checked : box12112_18_gram264.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram262_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram264_run (by decide +kernel)

def box12112_18_gram262 : Tree 12 := .split 10 0x9071706395629031768391839362653261326032 2 8 (-126806222895173) box12112_18_gram263 box12112_18_gram264
private theorem box12112_18_gram262_checked : box12112_18_gram262.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram260_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram262_run box12112_18_gram262_left_eq box12112_18_gram262_right_eq box12112_18_gram263_checked box12112_18_gram264_checked

def box12112_18_gram260 : Tree 12 := .split 10 0x9271728391837263936286328132503292712130 3 6 (-18970789882913) box12112_18_gram261 box12112_18_gram262
private theorem box12112_18_gram260_checked : box12112_18_gram260.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram250_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram260_run box12112_18_gram260_left_eq box12112_18_gram260_right_eq box12112_18_gram261_checked box12112_18_gram262_checked

def box12112_18_gram250 : Tree 12 := .split 0 0x0 2 3 (64156054037244) box12112_18_gram251 box12112_18_gram260
private theorem box12112_18_gram250_checked : box12112_18_gram250.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram248_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram250_run box12112_18_gram250_left_eq box12112_18_gram250_right_eq box12112_18_gram251_checked box12112_18_gram260_checked

def box12112_18_gram248 : Tree 12 := .split 7 0x5132512086737263506365326032 2 8 (-138304980232202) box12112_18_gram249 box12112_18_gram250
private theorem box12112_18_gram248_checked : box12112_18_gram248.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram247_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram248_run box12112_18_gram248_left_eq box12112_18_gram248_right_eq box12112_18_gram249_checked box12112_18_gram250_checked

private def box12112_18_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram247_right.bind (run row12112Orientation.signs 6 0x513251208673506365326032))).map Grid.toRows)
private def box12112_18_gram265_run0 : Option (Grid 12) := box12112_18_gram265_run0Rows.map Grid.ofRows
private theorem box12112_18_gram265_run0_eq : (box12112_18_gram247_right.bind (run row12112Orientation.signs 6 0x513251208673506365326032)) = box12112_18_gram265_run0 := by decide +kernel

private theorem box12112_18_gram265_run : box12112_18_gram247_right.bind (run row12112Orientation.signs 6 0x513251208673506365326032) = box12112_18_gram265_run0 :=
  box12112_18_gram265_run0_eq

private def box12112_18_gram265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram265_run0 0 0 2 8 (-138304980232202) false).map Grid.toRows)
private def box12112_18_gram265_left : Option (Grid 12) := box12112_18_gram265_leftRows.map Grid.ofRows
private theorem box12112_18_gram265_left_eq : splitChild? row12112Orientation.signs box12112_18_gram265_run0 0 0 2 8 (-138304980232202) false = box12112_18_gram265_left := by decide +kernel

private def box12112_18_gram265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram265_run0 0 0 2 8 (-138304980232202) true).map Grid.toRows)
private def box12112_18_gram265_right : Option (Grid 12) := box12112_18_gram265_rightRows.map Grid.ofRows
private theorem box12112_18_gram265_right_eq : splitChild? row12112Orientation.signs box12112_18_gram265_run0 0 0 2 8 (-138304980232202) true = box12112_18_gram265_right := by decide +kernel

private def box12112_18_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram265_left.bind (run row12112Orientation.signs 7 0x7285752191839362927172838132))).map Grid.toRows)
private def box12112_18_gram266_run0 : Option (Grid 12) := box12112_18_gram266_run0Rows.map Grid.ofRows
private theorem box12112_18_gram266_run0_eq : (box12112_18_gram265_left.bind (run row12112Orientation.signs 7 0x7285752191839362927172838132)) = box12112_18_gram266_run0 := by decide +kernel

private theorem box12112_18_gram266_run : box12112_18_gram265_left.bind (run row12112Orientation.signs 7 0x7285752191839362927172838132) = box12112_18_gram266_run0 :=
  box12112_18_gram266_run0_eq

private def box12112_18_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram266_run0 0 0 2 3 (64156054037244) false).map Grid.toRows)
private def box12112_18_gram266_left : Option (Grid 12) := box12112_18_gram266_leftRows.map Grid.ofRows
private theorem box12112_18_gram266_left_eq : splitChild? row12112Orientation.signs box12112_18_gram266_run0 0 0 2 3 (64156054037244) false = box12112_18_gram266_left := by decide +kernel

private def box12112_18_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram266_run0 0 0 2 3 (64156054037244) true).map Grid.toRows)
private def box12112_18_gram266_right : Option (Grid 12) := box12112_18_gram266_rightRows.map Grid.ofRows
private theorem box12112_18_gram266_right_eq : splitChild? row12112Orientation.signs box12112_18_gram266_run0 0 0 2 3 (64156054037244) true = box12112_18_gram266_right := by decide +kernel

private def box12112_18_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram266_left.bind (run row12112Orientation.signs 17 0x92719071703272857283918371839362906281528052863281325132503275212130))).map Grid.toRows)
private def box12112_18_gram267_run0 : Option (Grid 12) := box12112_18_gram267_run0Rows.map Grid.ofRows
private theorem box12112_18_gram267_run0_eq : (box12112_18_gram266_left.bind (run row12112Orientation.signs 17 0x92719071703272857283918371839362906281528052863281325132503275212130)) = box12112_18_gram267_run0 := by decide +kernel

private theorem box12112_18_gram267_run : box12112_18_gram266_left.bind (run row12112Orientation.signs 17 0x92719071703272857283918371839362906281528052863281325132503275212130) = box12112_18_gram267_run0 :=
  box12112_18_gram267_run0_eq

private def box12112_18_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram267_run0 0 0 3 6 (4846927394696) false).map Grid.toRows)
private def box12112_18_gram267_left : Option (Grid 12) := box12112_18_gram267_leftRows.map Grid.ofRows
private theorem box12112_18_gram267_left_eq : splitChild? row12112Orientation.signs box12112_18_gram267_run0 0 0 3 6 (4846927394696) false = box12112_18_gram267_left := by decide +kernel

private def box12112_18_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram267_run0 0 0 3 6 (4846927394696) true).map Grid.toRows)
private def box12112_18_gram267_right : Option (Grid 12) := box12112_18_gram267_rightRows.map Grid.ofRows
private theorem box12112_18_gram267_right_eq : splitChild? row12112Orientation.signs box12112_18_gram267_run0 0 0 3 6 (4846927394696) true = box12112_18_gram267_right := by decide +kernel

private def box12112_18_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram267_left.bind (run row12112Orientation.signs 9 0x619881969186816386909062863261326032))).map Grid.toRows)
private def box12112_18_gram268_run0 : Option (Grid 12) := box12112_18_gram268_run0Rows.map Grid.ofRows
private theorem box12112_18_gram268_run0_eq : (box12112_18_gram267_left.bind (run row12112Orientation.signs 9 0x619881969186816386909062863261326032)) = box12112_18_gram268_run0 := by decide +kernel

private theorem box12112_18_gram268_run : box12112_18_gram267_left.bind (run row12112Orientation.signs 9 0x619881969186816386909062863261326032) = box12112_18_gram268_run0 :=
  box12112_18_gram268_run0_eq

def box12112_18_gram268 : Tree 12 := .close 9 0x619881969186816386909062863261326032
private theorem box12112_18_gram268_checked : box12112_18_gram268.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram267_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram268_run (by decide +kernel)

private def box12112_18_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram267_right.bind (run row12112Orientation.signs 29 0x86418690849061988196908691838163936284919071403186909286718381637063439190718690768391838673706393629062763261326032))).map Grid.toRows)
private def box12112_18_gram269_run0 : Option (Grid 12) := box12112_18_gram269_run0Rows.map Grid.ofRows
private theorem box12112_18_gram269_run0_eq : (box12112_18_gram267_right.bind (run row12112Orientation.signs 29 0x86418690849061988196908691838163936284919071403186909286718381637063439190718690768391838673706393629062763261326032)) = box12112_18_gram269_run0 := by decide +kernel

private theorem box12112_18_gram269_run : box12112_18_gram267_right.bind (run row12112Orientation.signs 29 0x86418690849061988196908691838163936284919071403186909286718381637063439190718690768391838673706393629062763261326032) = box12112_18_gram269_run0 :=
  box12112_18_gram269_run0_eq

def box12112_18_gram269 : Tree 12 := .close 29 0x86418690849061988196908691838163936284919071403186909286718381637063439190718690768391838673706393629062763261326032
private theorem box12112_18_gram269_checked : box12112_18_gram269.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram267_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram269_run (by decide +kernel)

def box12112_18_gram267 : Tree 12 := .split 17 0x92719071703272857283918371839362906281528052863281325132503275212130 3 6 (4846927394696) box12112_18_gram268 box12112_18_gram269
private theorem box12112_18_gram267_checked : box12112_18_gram267.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram266_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram267_run box12112_18_gram267_left_eq box12112_18_gram267_right_eq box12112_18_gram268_checked box12112_18_gram269_checked

private def box12112_18_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram266_right.bind (run row12112Orientation.signs 6 0x928692639382863292712130))).map Grid.toRows)
private def box12112_18_gram270_run0 : Option (Grid 12) := box12112_18_gram270_run0Rows.map Grid.ofRows
private theorem box12112_18_gram270_run0_eq : (box12112_18_gram266_right.bind (run row12112Orientation.signs 6 0x928692639382863292712130)) = box12112_18_gram270_run0 := by decide +kernel

private theorem box12112_18_gram270_run : box12112_18_gram266_right.bind (run row12112Orientation.signs 6 0x928692639382863292712130) = box12112_18_gram270_run0 :=
  box12112_18_gram270_run0_eq

def box12112_18_gram270 : Tree 12 := .close 6 0x928692639382863292712130
private theorem box12112_18_gram270_checked : box12112_18_gram270.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram266_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram270_run (by decide +kernel)

def box12112_18_gram266 : Tree 12 := .split 7 0x7285752191839362927172838132 2 3 (64156054037244) box12112_18_gram267 box12112_18_gram270
private theorem box12112_18_gram266_checked : box12112_18_gram266.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram265_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram266_run box12112_18_gram266_left_eq box12112_18_gram266_right_eq box12112_18_gram267_checked box12112_18_gram270_checked

private theorem box12112_18_gram271_run : box12112_18_gram265_right.bind (run row12112Orientation.signs 0 0x0) = box12112_18_gram265_right :=
  run_from_zero row12112Orientation.signs 0 box12112_18_gram265_right

private def box12112_18_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram265_right 0 0 2 3 (64156054037244) false).map Grid.toRows)
private def box12112_18_gram271_left : Option (Grid 12) := box12112_18_gram271_leftRows.map Grid.ofRows
private theorem box12112_18_gram271_left_eq : splitChild? row12112Orientation.signs box12112_18_gram265_right 0 0 2 3 (64156054037244) false = box12112_18_gram271_left := by decide +kernel

private def box12112_18_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram265_right 0 0 2 3 (64156054037244) true).map Grid.toRows)
private def box12112_18_gram271_right : Option (Grid 12) := box12112_18_gram271_rightRows.map Grid.ofRows
private theorem box12112_18_gram271_right_eq : splitChild? row12112Orientation.signs box12112_18_gram265_right 0 0 2 3 (64156054037244) true = box12112_18_gram271_right := by decide +kernel

private def box12112_18_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram271_left.bind (run row12112Orientation.signs 11 0x72859271752172857521728586528152653251322130))).map Grid.toRows)
private def box12112_18_gram272_run0 : Option (Grid 12) := box12112_18_gram272_run0Rows.map Grid.ofRows
private theorem box12112_18_gram272_run0_eq : (box12112_18_gram271_left.bind (run row12112Orientation.signs 11 0x72859271752172857521728586528152653251322130)) = box12112_18_gram272_run0 := by decide +kernel

private theorem box12112_18_gram272_run : box12112_18_gram271_left.bind (run row12112Orientation.signs 11 0x72859271752172857521728586528152653251322130) = box12112_18_gram272_run0 :=
  box12112_18_gram272_run0_eq

private def box12112_18_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram272_run0 0 0 3 6 (4846927394696) false).map Grid.toRows)
private def box12112_18_gram272_left : Option (Grid 12) := box12112_18_gram272_leftRows.map Grid.ofRows
private theorem box12112_18_gram272_left_eq : splitChild? row12112Orientation.signs box12112_18_gram272_run0 0 0 3 6 (4846927394696) false = box12112_18_gram272_left := by decide +kernel

private def box12112_18_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram272_run0 0 0 3 6 (4846927394696) true).map Grid.toRows)
private def box12112_18_gram272_right : Option (Grid 12) := box12112_18_gram272_rightRows.map Grid.ofRows
private theorem box12112_18_gram272_right_eq : splitChild? row12112Orientation.signs box12112_18_gram272_run0 0 0 3 6 (4846927394696) true = box12112_18_gram272_right := by decide +kernel

private def box12112_18_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram272_left.bind (run row12112Orientation.signs 5 0x9362b162906261326032))).map Grid.toRows)
private def box12112_18_gram273_run0 : Option (Grid 12) := box12112_18_gram273_run0Rows.map Grid.ofRows
private theorem box12112_18_gram273_run0_eq : (box12112_18_gram272_left.bind (run row12112Orientation.signs 5 0x9362b162906261326032)) = box12112_18_gram273_run0 := by decide +kernel

private theorem box12112_18_gram273_run : box12112_18_gram272_left.bind (run row12112Orientation.signs 5 0x9362b162906261326032) = box12112_18_gram273_run0 :=
  box12112_18_gram273_run0_eq

private def box12112_18_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram273_run0 0 0 2 8 (-126806222895173) false).map Grid.toRows)
private def box12112_18_gram273_left : Option (Grid 12) := box12112_18_gram273_leftRows.map Grid.ofRows
private theorem box12112_18_gram273_left_eq : splitChild? row12112Orientation.signs box12112_18_gram273_run0 0 0 2 8 (-126806222895173) false = box12112_18_gram273_left := by decide +kernel

private def box12112_18_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram273_run0 0 0 2 8 (-126806222895173) true).map Grid.toRows)
private def box12112_18_gram273_right : Option (Grid 12) := box12112_18_gram273_rightRows.map Grid.ofRows
private theorem box12112_18_gram273_right_eq : splitChild? row12112Orientation.signs box12112_18_gram273_run0 0 0 2 8 (-126806222895173) true = box12112_18_gram273_right := by decide +kernel

private def box12112_18_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram273_left.bind (run row12112Orientation.signs 7 0x9071728570637683918386328132))).map Grid.toRows)
private def box12112_18_gram274_run0 : Option (Grid 12) := box12112_18_gram274_run0Rows.map Grid.ofRows
private theorem box12112_18_gram274_run0_eq : (box12112_18_gram273_left.bind (run row12112Orientation.signs 7 0x9071728570637683918386328132)) = box12112_18_gram274_run0 := by decide +kernel

private theorem box12112_18_gram274_run : box12112_18_gram273_left.bind (run row12112Orientation.signs 7 0x9071728570637683918386328132) = box12112_18_gram274_run0 :=
  box12112_18_gram274_run0_eq

private def box12112_18_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram274_run0 0 0 2 3 (57349612841355) false).map Grid.toRows)
private def box12112_18_gram274_left : Option (Grid 12) := box12112_18_gram274_leftRows.map Grid.ofRows
private theorem box12112_18_gram274_left_eq : splitChild? row12112Orientation.signs box12112_18_gram274_run0 0 0 2 3 (57349612841355) false = box12112_18_gram274_left := by decide +kernel

private def box12112_18_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram274_run0 0 0 2 3 (57349612841355) true).map Grid.toRows)
private def box12112_18_gram274_right : Option (Grid 12) := box12112_18_gram274_rightRows.map Grid.ofRows
private theorem box12112_18_gram274_right_eq : splitChild? row12112Orientation.signs box12112_18_gram274_run0 0 0 2 3 (57349612841355) true = box12112_18_gram274_right := by decide +kernel

private def box12112_18_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram274_left.bind (run row12112Orientation.signs 18 0x71b6b1a5b563b372b1727632653271325132b276a1947683728353828632613286902130))).map Grid.toRows)
private def box12112_18_gram275_run0 : Option (Grid 12) := box12112_18_gram275_run0Rows.map Grid.ofRows
private theorem box12112_18_gram275_run0_eq : (box12112_18_gram274_left.bind (run row12112Orientation.signs 18 0x71b6b1a5b563b372b1727632653271325132b276a1947683728353828632613286902130)) = box12112_18_gram275_run0 := by decide +kernel

private theorem box12112_18_gram275_run : box12112_18_gram274_left.bind (run row12112Orientation.signs 18 0x71b6b1a5b563b372b1727632653271325132b276a1947683728353828632613286902130) = box12112_18_gram275_run0 :=
  box12112_18_gram275_run0_eq

def box12112_18_gram275 : Tree 12 := .close 18 0x71b6b1a5b563b372b1727632653271325132b276a1947683728353828632613286902130
private theorem box12112_18_gram275_checked : box12112_18_gram275.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram274_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram275_run (by decide +kernel)

private def box12112_18_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram274_right.bind (run row12112Orientation.signs 15 0x619881969183869293629271928672839183718386328132613286902130))).map Grid.toRows)
private def box12112_18_gram276_run0 : Option (Grid 12) := box12112_18_gram276_run0Rows.map Grid.ofRows
private theorem box12112_18_gram276_run0_eq : (box12112_18_gram274_right.bind (run row12112Orientation.signs 15 0x619881969183869293629271928672839183718386328132613286902130)) = box12112_18_gram276_run0 := by decide +kernel

private theorem box12112_18_gram276_run : box12112_18_gram274_right.bind (run row12112Orientation.signs 15 0x619881969183869293629271928672839183718386328132613286902130) = box12112_18_gram276_run0 :=
  box12112_18_gram276_run0_eq

def box12112_18_gram276 : Tree 12 := .close 15 0x619881969183869293629271928672839183718386328132613286902130
private theorem box12112_18_gram276_checked : box12112_18_gram276.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram274_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram276_run (by decide +kernel)

def box12112_18_gram274 : Tree 12 := .split 7 0x9071728570637683918386328132 2 3 (57349612841355) box12112_18_gram275 box12112_18_gram276
private theorem box12112_18_gram274_checked : box12112_18_gram274.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram273_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram274_run box12112_18_gram274_left_eq box12112_18_gram274_right_eq box12112_18_gram275_checked box12112_18_gram276_checked

private def box12112_18_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram273_right.bind (run row12112Orientation.signs 21 0xb172713272b1b1a5b563b263b372b172b263b37265327132b276a1947683728391835382518286328132))).map Grid.toRows)
private def box12112_18_gram277_run0 : Option (Grid 12) := box12112_18_gram277_run0Rows.map Grid.ofRows
private theorem box12112_18_gram277_run0_eq : (box12112_18_gram273_right.bind (run row12112Orientation.signs 21 0xb172713272b1b1a5b563b263b372b172b263b37265327132b276a1947683728391835382518286328132)) = box12112_18_gram277_run0 := by decide +kernel

private theorem box12112_18_gram277_run : box12112_18_gram273_right.bind (run row12112Orientation.signs 21 0xb172713272b1b1a5b563b263b372b172b263b37265327132b276a1947683728391835382518286328132) = box12112_18_gram277_run0 :=
  box12112_18_gram277_run0_eq

def box12112_18_gram277 : Tree 12 := .close 21 0xb172713272b1b1a5b563b263b372b172b263b37265327132b276a1947683728391835382518286328132
private theorem box12112_18_gram277_checked : box12112_18_gram277.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram273_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram277_run (by decide +kernel)

def box12112_18_gram273 : Tree 12 := .split 5 0x9362b162906261326032 2 8 (-126806222895173) box12112_18_gram274 box12112_18_gram277
private theorem box12112_18_gram273_checked : box12112_18_gram273.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram272_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram273_run box12112_18_gram273_left_eq box12112_18_gram273_right_eq box12112_18_gram274_checked box12112_18_gram277_checked

private def box12112_18_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram272_right.bind (run row12112Orientation.signs 4 0xb162865265326132))).map Grid.toRows)
private def box12112_18_gram278_run0 : Option (Grid 12) := box12112_18_gram278_run0Rows.map Grid.ofRows
private theorem box12112_18_gram278_run0_eq : (box12112_18_gram272_right.bind (run row12112Orientation.signs 4 0xb162865265326132)) = box12112_18_gram278_run0 := by decide +kernel

private theorem box12112_18_gram278_run : box12112_18_gram272_right.bind (run row12112Orientation.signs 4 0xb162865265326132) = box12112_18_gram278_run0 :=
  box12112_18_gram278_run0_eq

private def box12112_18_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram278_run0 0 0 2 8 (-126806222895173) false).map Grid.toRows)
private def box12112_18_gram278_left : Option (Grid 12) := box12112_18_gram278_leftRows.map Grid.ofRows
private theorem box12112_18_gram278_left_eq : splitChild? row12112Orientation.signs box12112_18_gram278_run0 0 0 2 8 (-126806222895173) false = box12112_18_gram278_left := by decide +kernel

private def box12112_18_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram278_run0 0 0 2 8 (-126806222895173) true).map Grid.toRows)
private def box12112_18_gram278_right : Option (Grid 12) := box12112_18_gram278_rightRows.map Grid.ofRows
private theorem box12112_18_gram278_right_eq : splitChild? row12112Orientation.signs box12112_18_gram278_run0 0 0 2 8 (-126806222895173) true = box12112_18_gram278_right := by decide +kernel

private def box12112_18_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram278_left.bind (run row12112Orientation.signs 32 0xb1a57285b563b263b372b1327521b321b1a5a1949183b563b263b372b263b3729362b263b372b1327132927172859183b263b372b263b3729362b263b37275217285b263b3727132927175217285b26375327132728575217283718381528132))).map Grid.toRows)
private def box12112_18_gram279_run0 : Option (Grid 12) := box12112_18_gram279_run0Rows.map Grid.ofRows
private theorem box12112_18_gram279_run0_eq : (box12112_18_gram278_left.bind (run row12112Orientation.signs 32 0xb1a57285b563b263b372b1327521b321b1a5a1949183b563b263b372b263b3729362b263b372b1327132927172859183b263b372b263b3729362b263b37275217285b263b3727132927175217285b26375327132728575217283718381528132)) = box12112_18_gram279_run0 := by decide +kernel

private def box12112_18_gram279_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram279_run0.bind (run row12112Orientation.signs 16 0xb1a57285b563b263b372b1327521b321b1a5a1949183b563b263b372b263b372))).map Grid.toRows)
private def box12112_18_gram279_run32 : Option (Grid 12) := box12112_18_gram279_run32Rows.map Grid.ofRows
private theorem box12112_18_gram279_run32_eq : (box12112_18_gram279_run0.bind (run row12112Orientation.signs 16 0xb1a57285b563b263b372b1327521b321b1a5a1949183b563b263b372b263b372)) = box12112_18_gram279_run32 := by decide +kernel

private theorem box12112_18_gram279_run : box12112_18_gram278_left.bind (run row12112Orientation.signs 48 0xb1a57285b563b263b372b1327521b321b1a5a1949183b563b263b372b263b3729362b263b372b1327132927172859183b263b372b263b3729362b263b37275217285b263b3727132927175217285b26375327132728575217283718381528132) = box12112_18_gram279_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0xb1a57285b563b263b372b1327521b321b1a5a1949183b563b263b372b263b3729362b263b372b1327132927172859183b263b372b263b3729362b263b37275217285b263b3727132927175217285b26375327132728575217283718381528132 box12112_18_gram279_run0_eq (box12112_18_gram279_run32_eq)

private def box12112_18_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram279_run32 0 0 2 3 (57349612841355) false).map Grid.toRows)
private def box12112_18_gram279_left : Option (Grid 12) := box12112_18_gram279_leftRows.map Grid.ofRows
private theorem box12112_18_gram279_left_eq : splitChild? row12112Orientation.signs box12112_18_gram279_run32 0 0 2 3 (57349612841355) false = box12112_18_gram279_left := by decide +kernel

private def box12112_18_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram279_run32 0 0 2 3 (57349612841355) true).map Grid.toRows)
private def box12112_18_gram279_right : Option (Grid 12) := box12112_18_gram279_rightRows.map Grid.ofRows
private theorem box12112_18_gram279_right_eq : splitChild? row12112Orientation.signs box12112_18_gram279_run32 0 0 2 3 (57349612841355) true = box12112_18_gram279_right := by decide +kernel

private def box12112_18_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram279_left.bind (run row12112Orientation.signs 12 0x21b7b1a5a19472839183b563b2635382b372936271325132))).map Grid.toRows)
private def box12112_18_gram280_run0 : Option (Grid 12) := box12112_18_gram280_run0Rows.map Grid.ofRows
private theorem box12112_18_gram280_run0_eq : (box12112_18_gram279_left.bind (run row12112Orientation.signs 12 0x21b7b1a5a19472839183b563b2635382b372936271325132)) = box12112_18_gram280_run0 := by decide +kernel

private theorem box12112_18_gram280_run : box12112_18_gram279_left.bind (run row12112Orientation.signs 12 0x21b7b1a5a19472839183b563b2635382b372936271325132) = box12112_18_gram280_run0 :=
  box12112_18_gram280_run0_eq

def box12112_18_gram280 : Tree 12 := .close 12 0x21b7b1a5a19472839183b563b2635382b372936271325132
private theorem box12112_18_gram280_checked : box12112_18_gram280.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram279_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram280_run (by decide +kernel)

private def box12112_18_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram279_right.bind (run row12112Orientation.signs 15 0x51bab1a5a1949183b563b3729362a1526532b1325132a2b1a251b3212130))).map Grid.toRows)
private def box12112_18_gram281_run0 : Option (Grid 12) := box12112_18_gram281_run0Rows.map Grid.ofRows
private theorem box12112_18_gram281_run0_eq : (box12112_18_gram279_right.bind (run row12112Orientation.signs 15 0x51bab1a5a1949183b563b3729362a1526532b1325132a2b1a251b3212130)) = box12112_18_gram281_run0 := by decide +kernel

private theorem box12112_18_gram281_run : box12112_18_gram279_right.bind (run row12112Orientation.signs 15 0x51bab1a5a1949183b563b3729362a1526532b1325132a2b1a251b3212130) = box12112_18_gram281_run0 :=
  box12112_18_gram281_run0_eq

def box12112_18_gram281 : Tree 12 := .close 15 0x51bab1a5a1949183b563b3729362a1526532b1325132a2b1a251b3212130
private theorem box12112_18_gram281_checked : box12112_18_gram281.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram279_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram281_run (by decide +kernel)

def box12112_18_gram279 : Tree 12 := .split 48 0xb1a57285b563b263b372b1327521b321b1a5a1949183b563b263b372b263b3729362b263b372b1327132927172859183b263b372b263b3729362b263b37275217285b263b3727132927175217285b26375327132728575217283718381528132 2 3 (57349612841355) box12112_18_gram280 box12112_18_gram281
private theorem box12112_18_gram279_checked : box12112_18_gram279.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram278_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram279_run box12112_18_gram279_left_eq box12112_18_gram279_right_eq box12112_18_gram280_checked box12112_18_gram281_checked

private def box12112_18_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram278_right.bind (run row12112Orientation.signs 18 0x21b7b1a5b563b263b372b263b37265327132b276a1947683728353829182518286328132))).map Grid.toRows)
private def box12112_18_gram282_run0 : Option (Grid 12) := box12112_18_gram282_run0Rows.map Grid.ofRows
private theorem box12112_18_gram282_run0_eq : (box12112_18_gram278_right.bind (run row12112Orientation.signs 18 0x21b7b1a5b563b263b372b263b37265327132b276a1947683728353829182518286328132)) = box12112_18_gram282_run0 := by decide +kernel

private theorem box12112_18_gram282_run : box12112_18_gram278_right.bind (run row12112Orientation.signs 18 0x21b7b1a5b563b263b372b263b37265327132b276a1947683728353829182518286328132) = box12112_18_gram282_run0 :=
  box12112_18_gram282_run0_eq

def box12112_18_gram282 : Tree 12 := .close 18 0x21b7b1a5b563b263b372b263b37265327132b276a1947683728353829182518286328132
private theorem box12112_18_gram282_checked : box12112_18_gram282.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram278_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram282_run (by decide +kernel)

def box12112_18_gram278 : Tree 12 := .split 4 0xb162865265326132 2 8 (-126806222895173) box12112_18_gram279 box12112_18_gram282
private theorem box12112_18_gram278_checked : box12112_18_gram278.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram272_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram278_run box12112_18_gram278_left_eq box12112_18_gram278_right_eq box12112_18_gram279_checked box12112_18_gram282_checked

def box12112_18_gram272 : Tree 12 := .split 11 0x72859271752172857521728586528152653251322130 3 6 (4846927394696) box12112_18_gram273 box12112_18_gram278
private theorem box12112_18_gram272_checked : box12112_18_gram272.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram271_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram272_run box12112_18_gram272_left_eq box12112_18_gram272_right_eq box12112_18_gram273_checked box12112_18_gram278_checked

private def box12112_18_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram271_right.bind (run row12112Orientation.signs 7 0x9271718372638152863281322130))).map Grid.toRows)
private def box12112_18_gram283_run0 : Option (Grid 12) := box12112_18_gram283_run0Rows.map Grid.ofRows
private theorem box12112_18_gram283_run0_eq : (box12112_18_gram271_right.bind (run row12112Orientation.signs 7 0x9271718372638152863281322130)) = box12112_18_gram283_run0 := by decide +kernel

private theorem box12112_18_gram283_run : box12112_18_gram271_right.bind (run row12112Orientation.signs 7 0x9271718372638152863281322130) = box12112_18_gram283_run0 :=
  box12112_18_gram283_run0_eq

private def box12112_18_gram283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram283_run0 0 0 3 6 (4846927394696) false).map Grid.toRows)
private def box12112_18_gram283_left : Option (Grid 12) := box12112_18_gram283_leftRows.map Grid.ofRows
private theorem box12112_18_gram283_left_eq : splitChild? row12112Orientation.signs box12112_18_gram283_run0 0 0 3 6 (4846927394696) false = box12112_18_gram283_left := by decide +kernel

private def box12112_18_gram283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram283_run0 0 0 3 6 (4846927394696) true).map Grid.toRows)
private def box12112_18_gram283_right : Option (Grid 12) := box12112_18_gram283_rightRows.map Grid.ofRows
private theorem box12112_18_gram283_right_eq : splitChild? row12112Orientation.signs box12112_18_gram283_run0 0 0 3 6 (4846927394696) true = box12112_18_gram283_right := by decide +kernel

private def box12112_18_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram283_left.bind (run row12112Orientation.signs 32 0x8241823184904210429681969286918690866194826386906480908681638063906284919271907186909286918371838163806393629062927190718690928671838163806386909071706376839183867393629062863261326032))).map Grid.toRows)
private def box12112_18_gram284_run0 : Option (Grid 12) := box12112_18_gram284_run0Rows.map Grid.ofRows
private theorem box12112_18_gram284_run0_eq : (box12112_18_gram283_left.bind (run row12112Orientation.signs 32 0x8241823184904210429681969286918690866194826386906480908681638063906284919271907186909286918371838163806393629062927190718690928671838163806386909071706376839183867393629062863261326032)) = box12112_18_gram284_run0 := by decide +kernel

private def box12112_18_gram284_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram284_run0.bind (run row12112Orientation.signs 14 0x82418231849042104296819692869186908661948263869064809086))).map Grid.toRows)
private def box12112_18_gram284_run32 : Option (Grid 12) := box12112_18_gram284_run32Rows.map Grid.ofRows
private theorem box12112_18_gram284_run32_eq : (box12112_18_gram284_run0.bind (run row12112Orientation.signs 14 0x82418231849042104296819692869186908661948263869064809086)) = box12112_18_gram284_run32 := by decide +kernel

private theorem box12112_18_gram284_run : box12112_18_gram283_left.bind (run row12112Orientation.signs 46 0x8241823184904210429681969286918690866194826386906480908681638063906284919271907186909286918371838163806393629062927190718690928671838163806386909071706376839183867393629062863261326032) = box12112_18_gram284_run32 :=
  run_from_eq row12112Orientation.signs 32 14 0x8241823184904210429681969286918690866194826386906480908681638063906284919271907186909286918371838163806393629062927190718690928671838163806386909071706376839183867393629062863261326032 box12112_18_gram284_run0_eq (box12112_18_gram284_run32_eq)

def box12112_18_gram284 : Tree 12 := .close 46 0x8241823184904210429681969286918690866194826386906480908681638063906284919271907186909286918371838163806393629062927190718690928671838163806386909071706376839183867393629062863261326032
private theorem box12112_18_gram284_checked : box12112_18_gram284.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram283_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram284_run (by decide +kernel)

private def box12112_18_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram283_right.bind (run row12112Orientation.signs 11 0x90719183706393627683b16290628652653261326032))).map Grid.toRows)
private def box12112_18_gram285_run0 : Option (Grid 12) := box12112_18_gram285_run0Rows.map Grid.ofRows
private theorem box12112_18_gram285_run0_eq : (box12112_18_gram283_right.bind (run row12112Orientation.signs 11 0x90719183706393627683b16290628652653261326032)) = box12112_18_gram285_run0 := by decide +kernel

private theorem box12112_18_gram285_run : box12112_18_gram283_right.bind (run row12112Orientation.signs 11 0x90719183706393627683b16290628652653261326032) = box12112_18_gram285_run0 :=
  box12112_18_gram285_run0_eq

private def box12112_18_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram285_run0 0 0 2 8 (-126806222895173) false).map Grid.toRows)
private def box12112_18_gram285_left : Option (Grid 12) := box12112_18_gram285_leftRows.map Grid.ofRows
private theorem box12112_18_gram285_left_eq : splitChild? row12112Orientation.signs box12112_18_gram285_run0 0 0 2 8 (-126806222895173) false = box12112_18_gram285_left := by decide +kernel

private def box12112_18_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram285_run0 0 0 2 8 (-126806222895173) true).map Grid.toRows)
private def box12112_18_gram285_right : Option (Grid 12) := box12112_18_gram285_rightRows.map Grid.ofRows
private theorem box12112_18_gram285_right_eq : splitChild? row12112Orientation.signs box12112_18_gram285_run0 0 0 2 8 (-126806222895173) true = box12112_18_gram285_right := by decide +kernel

private def box12112_18_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram285_left.bind (run row12112Orientation.signs 10 0x8196918386929362927192867283863281328690))).map Grid.toRows)
private def box12112_18_gram286_run0 : Option (Grid 12) := box12112_18_gram286_run0Rows.map Grid.ofRows
private theorem box12112_18_gram286_run0_eq : (box12112_18_gram285_left.bind (run row12112Orientation.signs 10 0x8196918386929362927192867283863281328690)) = box12112_18_gram286_run0 := by decide +kernel

private theorem box12112_18_gram286_run : box12112_18_gram285_left.bind (run row12112Orientation.signs 10 0x8196918386929362927192867283863281328690) = box12112_18_gram286_run0 :=
  box12112_18_gram286_run0_eq

def box12112_18_gram286 : Tree 12 := .close 10 0x8196918386929362927192867283863281328690
private theorem box12112_18_gram286_checked : box12112_18_gram286.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram285_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram286_run (by decide +kernel)

private def box12112_18_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram285_right.bind (run row12112Orientation.signs 2 0x76838690))).map Grid.toRows)
private def box12112_18_gram287_run0 : Option (Grid 12) := box12112_18_gram287_run0Rows.map Grid.ofRows
private theorem box12112_18_gram287_run0_eq : (box12112_18_gram285_right.bind (run row12112Orientation.signs 2 0x76838690)) = box12112_18_gram287_run0 := by decide +kernel

private theorem box12112_18_gram287_run : box12112_18_gram285_right.bind (run row12112Orientation.signs 2 0x76838690) = box12112_18_gram287_run0 :=
  box12112_18_gram287_run0_eq

private def box12112_18_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram287_run0 0 0 2 3 (70962495233132) false).map Grid.toRows)
private def box12112_18_gram287_left : Option (Grid 12) := box12112_18_gram287_leftRows.map Grid.ofRows
private theorem box12112_18_gram287_left_eq : splitChild? row12112Orientation.signs box12112_18_gram287_run0 0 0 2 3 (70962495233132) false = box12112_18_gram287_left := by decide +kernel

private def box12112_18_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram287_run0 0 0 2 3 (70962495233132) true).map Grid.toRows)
private def box12112_18_gram287_right : Option (Grid 12) := box12112_18_gram287_rightRows.map Grid.ofRows
private theorem box12112_18_gram287_right_eq : splitChild? row12112Orientation.signs box12112_18_gram287_run0 0 0 2 3 (70962495233132) true = box12112_18_gram287_right := by decide +kernel

private def box12112_18_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram287_left.bind (run row12112Orientation.signs 15 0x21b7b1a5a194b563b263b37271325132b276768372837263658253828632))).map Grid.toRows)
private def box12112_18_gram288_run0 : Option (Grid 12) := box12112_18_gram288_run0Rows.map Grid.ofRows
private theorem box12112_18_gram288_run0_eq : (box12112_18_gram287_left.bind (run row12112Orientation.signs 15 0x21b7b1a5a194b563b263b37271325132b276768372837263658253828632)) = box12112_18_gram288_run0 := by decide +kernel

private theorem box12112_18_gram288_run : box12112_18_gram287_left.bind (run row12112Orientation.signs 15 0x21b7b1a5a194b563b263b37271325132b276768372837263658253828632) = box12112_18_gram288_run0 :=
  box12112_18_gram288_run0_eq

def box12112_18_gram288 : Tree 12 := .close 15 0x21b7b1a5a194b563b263b37271325132b276768372837263658253828632
private theorem box12112_18_gram288_checked : box12112_18_gram288.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram287_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram288_run (by decide +kernel)

private def box12112_18_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram287_right.bind (run row12112Orientation.signs 14 0x81968163869291729271928672839183718372638632813261322130))).map Grid.toRows)
private def box12112_18_gram289_run0 : Option (Grid 12) := box12112_18_gram289_run0Rows.map Grid.ofRows
private theorem box12112_18_gram289_run0_eq : (box12112_18_gram287_right.bind (run row12112Orientation.signs 14 0x81968163869291729271928672839183718372638632813261322130)) = box12112_18_gram289_run0 := by decide +kernel

private theorem box12112_18_gram289_run : box12112_18_gram287_right.bind (run row12112Orientation.signs 14 0x81968163869291729271928672839183718372638632813261322130) = box12112_18_gram289_run0 :=
  box12112_18_gram289_run0_eq

def box12112_18_gram289 : Tree 12 := .close 14 0x81968163869291729271928672839183718372638632813261322130
private theorem box12112_18_gram289_checked : box12112_18_gram289.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram287_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram289_run (by decide +kernel)

def box12112_18_gram287 : Tree 12 := .split 2 0x76838690 2 3 (70962495233132) box12112_18_gram288 box12112_18_gram289
private theorem box12112_18_gram287_checked : box12112_18_gram287.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram285_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram287_run box12112_18_gram287_left_eq box12112_18_gram287_right_eq box12112_18_gram288_checked box12112_18_gram289_checked

def box12112_18_gram285 : Tree 12 := .split 11 0x90719183706393627683b16290628652653261326032 2 8 (-126806222895173) box12112_18_gram286 box12112_18_gram287
private theorem box12112_18_gram285_checked : box12112_18_gram285.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram283_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram285_run box12112_18_gram285_left_eq box12112_18_gram285_right_eq box12112_18_gram286_checked box12112_18_gram287_checked

def box12112_18_gram283 : Tree 12 := .split 7 0x9271718372638152863281322130 3 6 (4846927394696) box12112_18_gram284 box12112_18_gram285
private theorem box12112_18_gram283_checked : box12112_18_gram283.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram271_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram283_run box12112_18_gram283_left_eq box12112_18_gram283_right_eq box12112_18_gram284_checked box12112_18_gram285_checked

def box12112_18_gram271 : Tree 12 := .split 0 0x0 2 3 (64156054037244) box12112_18_gram272 box12112_18_gram283
private theorem box12112_18_gram271_checked : box12112_18_gram271.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram265_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram271_run box12112_18_gram271_left_eq box12112_18_gram271_right_eq box12112_18_gram272_checked box12112_18_gram283_checked

def box12112_18_gram265 : Tree 12 := .split 6 0x513251208673506365326032 2 8 (-138304980232202) box12112_18_gram266 box12112_18_gram271
private theorem box12112_18_gram265_checked : box12112_18_gram265.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram247_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram265_run box12112_18_gram265_left_eq box12112_18_gram265_right_eq box12112_18_gram266_checked box12112_18_gram271_checked

def box12112_18_gram247 : Tree 12 := .split 2 0x72832130 3 6 (-7061931244108) box12112_18_gram248 box12112_18_gram265
theorem box12112_18_gram247_checked : box12112_18_gram247.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram183_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram247_run box12112_18_gram247_left_eq box12112_18_gram247_right_eq box12112_18_gram248_checked box12112_18_gram265_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
