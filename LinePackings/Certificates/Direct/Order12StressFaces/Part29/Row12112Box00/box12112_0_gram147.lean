module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box00.Bounds

/-! # Gram checks for row 12112 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_0_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram131_right.bind (run row12112Orientation.signs 9 0x513292715120728350636532603272302130))).map Grid.toRows)
private def box12112_0_gram147_run0 : Option (Grid 12) := box12112_0_gram147_run0Rows.map Grid.ofRows
private theorem box12112_0_gram147_run0_eq : (box12112_0_gram131_right.bind (run row12112Orientation.signs 9 0x513292715120728350636532603272302130)) = box12112_0_gram147_run0 := by decide +kernel

private theorem box12112_0_gram147_run : box12112_0_gram131_right.bind (run row12112Orientation.signs 9 0x513292715120728350636532603272302130) = box12112_0_gram147_run0 :=
  box12112_0_gram147_run0_eq

private def box12112_0_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram147_run0 0 0 3 6 (-14848526844376) false).map Grid.toRows)
private def box12112_0_gram147_left : Option (Grid 12) := box12112_0_gram147_leftRows.map Grid.ofRows
private theorem box12112_0_gram147_left_eq : splitChild? row12112Orientation.signs box12112_0_gram147_run0 0 0 3 6 (-14848526844376) false = box12112_0_gram147_left := by decide +kernel

private def box12112_0_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram147_run0 0 0 3 6 (-14848526844376) true).map Grid.toRows)
private def box12112_0_gram147_right : Option (Grid 12) := box12112_0_gram147_rightRows.map Grid.ofRows
private theorem box12112_0_gram147_right_eq : splitChild? row12112Orientation.signs box12112_0_gram147_run0 0 0 3 6 (-14848526844376) true = box12112_0_gram147_right := by decide +kernel

private def box12112_0_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram147_left.bind (run row12112Orientation.signs 2 0x72639362))).map Grid.toRows)
private def box12112_0_gram148_run0 : Option (Grid 12) := box12112_0_gram148_run0Rows.map Grid.ofRows
private theorem box12112_0_gram148_run0_eq : (box12112_0_gram147_left.bind (run row12112Orientation.signs 2 0x72639362)) = box12112_0_gram148_run0 := by decide +kernel

private theorem box12112_0_gram148_run : box12112_0_gram147_left.bind (run row12112Orientation.signs 2 0x72639362) = box12112_0_gram148_run0 :=
  box12112_0_gram148_run0_eq

private def box12112_0_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram148_run0 0 0 2 8 (-132586579960204) false).map Grid.toRows)
private def box12112_0_gram148_left : Option (Grid 12) := box12112_0_gram148_leftRows.map Grid.ofRows
private theorem box12112_0_gram148_left_eq : splitChild? row12112Orientation.signs box12112_0_gram148_run0 0 0 2 8 (-132586579960204) false = box12112_0_gram148_left := by decide +kernel

private def box12112_0_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram148_run0 0 0 2 8 (-132586579960204) true).map Grid.toRows)
private def box12112_0_gram148_right : Option (Grid 12) := box12112_0_gram148_rightRows.map Grid.ofRows
private theorem box12112_0_gram148_right_eq : splitChild? row12112Orientation.signs box12112_0_gram148_run0 0 0 2 8 (-132586579960204) true = box12112_0_gram148_right := by decide +kernel

private def box12112_0_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram148_left.bind (run row12112Orientation.signs 13 0x9071703272859052927175217285752172839183958250828132))).map Grid.toRows)
private def box12112_0_gram149_run0 : Option (Grid 12) := box12112_0_gram149_run0Rows.map Grid.ofRows
private theorem box12112_0_gram149_run0_eq : (box12112_0_gram148_left.bind (run row12112Orientation.signs 13 0x9071703272859052927175217285752172839183958250828132)) = box12112_0_gram149_run0 := by decide +kernel

private theorem box12112_0_gram149_run : box12112_0_gram148_left.bind (run row12112Orientation.signs 13 0x9071703272859052927175217285752172839183958250828132) = box12112_0_gram149_run0 :=
  box12112_0_gram149_run0_eq

private def box12112_0_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram149_run0 0 0 2 3 (61338286135015) false).map Grid.toRows)
private def box12112_0_gram149_left : Option (Grid 12) := box12112_0_gram149_leftRows.map Grid.ofRows
private theorem box12112_0_gram149_left_eq : splitChild? row12112Orientation.signs box12112_0_gram149_run0 0 0 2 3 (61338286135015) false = box12112_0_gram149_left := by decide +kernel

private def box12112_0_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram149_run0 0 0 2 3 (61338286135015) true).map Grid.toRows)
private def box12112_0_gram149_right : Option (Grid 12) := box12112_0_gram149_rightRows.map Grid.ofRows
private theorem box12112_0_gram149_right_eq : splitChild? row12112Orientation.signs box12112_0_gram149_run0 0 0 2 3 (61338286135015) true = box12112_0_gram149_right := by decide +kernel

private def box12112_0_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram149_left.bind (run row12112Orientation.signs 30 0x928686928632927182969286713292718690728590657283918371838692958295629362906281528052863275326532813251326032503292712130))).map Grid.toRows)
private def box12112_0_gram150_run0 : Option (Grid 12) := box12112_0_gram150_run0Rows.map Grid.ofRows
private theorem box12112_0_gram150_run0_eq : (box12112_0_gram149_left.bind (run row12112Orientation.signs 30 0x928686928632927182969286713292718690728590657283918371838692958295629362906281528052863275326532813251326032503292712130)) = box12112_0_gram150_run0 := by decide +kernel

private theorem box12112_0_gram150_run : box12112_0_gram149_left.bind (run row12112Orientation.signs 30 0x928686928632927182969286713292718690728590657283918371838692958295629362906281528052863275326532813251326032503292712130) = box12112_0_gram150_run0 :=
  box12112_0_gram150_run0_eq

def box12112_0_gram150 : Tree 12 := .close 30 0x928686928632927182969286713292718690728590657283918371838692958295629362906281528052863275326532813251326032503292712130
private theorem box12112_0_gram150_checked : box12112_0_gram150.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram149_left = true :=
  Tree.checkToFrom_close_eq box12112_0_gram150_run (by decide +kernel)

private def box12112_0_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram149_right.bind (run row12112Orientation.signs 5 0x92868692863292712130))).map Grid.toRows)
private def box12112_0_gram151_run0 : Option (Grid 12) := box12112_0_gram151_run0Rows.map Grid.ofRows
private theorem box12112_0_gram151_run0_eq : (box12112_0_gram149_right.bind (run row12112Orientation.signs 5 0x92868692863292712130)) = box12112_0_gram151_run0 := by decide +kernel

private theorem box12112_0_gram151_run : box12112_0_gram149_right.bind (run row12112Orientation.signs 5 0x92868692863292712130) = box12112_0_gram151_run0 :=
  box12112_0_gram151_run0_eq

def box12112_0_gram151 : Tree 12 := .close 5 0x92868692863292712130
private theorem box12112_0_gram151_checked : box12112_0_gram151.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram149_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram151_run (by decide +kernel)

def box12112_0_gram149 : Tree 12 := .split 13 0x9071703272859052927175217285752172839183958250828132 2 3 (61338286135015) box12112_0_gram150 box12112_0_gram151
private theorem box12112_0_gram149_checked : box12112_0_gram149.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram148_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram149_run box12112_0_gram149_left_eq box12112_0_gram149_right_eq box12112_0_gram150_checked box12112_0_gram151_checked

private theorem box12112_0_gram152_run : box12112_0_gram148_right.bind (run row12112Orientation.signs 0 0x0) = box12112_0_gram148_right :=
  run_from_zero row12112Orientation.signs 0 box12112_0_gram148_right

private def box12112_0_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram148_right 0 0 2 3 (61338286135015) false).map Grid.toRows)
private def box12112_0_gram152_left : Option (Grid 12) := box12112_0_gram152_leftRows.map Grid.ofRows
private theorem box12112_0_gram152_left_eq : splitChild? row12112Orientation.signs box12112_0_gram148_right 0 0 2 3 (61338286135015) false = box12112_0_gram152_left := by decide +kernel

private def box12112_0_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram148_right 0 0 2 3 (61338286135015) true).map Grid.toRows)
private def box12112_0_gram152_right : Option (Grid 12) := box12112_0_gram152_rightRows.map Grid.ofRows
private theorem box12112_0_gram152_right_eq : splitChild? row12112Orientation.signs box12112_0_gram148_right 0 0 2 3 (61338286135015) true = box12112_0_gram152_right := by decide +kernel

private def box12112_0_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram152_left.bind (run row12112Orientation.signs 27 0xb263b372b263b372b263b372b263b372b263b372b263b3727132b296728372639271b165768372839183865265328132613251322130))).map Grid.toRows)
private def box12112_0_gram153_run0 : Option (Grid 12) := box12112_0_gram153_run0Rows.map Grid.ofRows
private theorem box12112_0_gram153_run0_eq : (box12112_0_gram152_left.bind (run row12112Orientation.signs 27 0xb263b372b263b372b263b372b263b372b263b372b263b3727132b296728372639271b165768372839183865265328132613251322130)) = box12112_0_gram153_run0 := by decide +kernel

private theorem box12112_0_gram153_run : box12112_0_gram152_left.bind (run row12112Orientation.signs 27 0xb263b372b263b372b263b372b263b372b263b372b263b3727132b296728372639271b165768372839183865265328132613251322130) = box12112_0_gram153_run0 :=
  box12112_0_gram153_run0_eq

private def box12112_0_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram153_run0 0 0 3 6 (-27005256174174) false).map Grid.toRows)
private def box12112_0_gram153_left : Option (Grid 12) := box12112_0_gram153_leftRows.map Grid.ofRows
private theorem box12112_0_gram153_left_eq : splitChild? row12112Orientation.signs box12112_0_gram153_run0 0 0 3 6 (-27005256174174) false = box12112_0_gram153_left := by decide +kernel

private def box12112_0_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram153_run0 0 0 3 6 (-27005256174174) true).map Grid.toRows)
private def box12112_0_gram153_right : Option (Grid 12) := box12112_0_gram153_rightRows.map Grid.ofRows
private theorem box12112_0_gram153_right_eq : splitChild? row12112Orientation.signs box12112_0_gram153_run0 0 0 3 6 (-27005256174174) true = box12112_0_gram153_right := by decide +kernel

private def box12112_0_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram153_left.bind (run row12112Orientation.signs 19 0x9286927686b376b37683b873b3729271b321b1a5a1949183b563b263b372936286326532b132))).map Grid.toRows)
private def box12112_0_gram154_run0 : Option (Grid 12) := box12112_0_gram154_run0Rows.map Grid.ofRows
private theorem box12112_0_gram154_run0_eq : (box12112_0_gram153_left.bind (run row12112Orientation.signs 19 0x9286927686b376b37683b873b3729271b321b1a5a1949183b563b263b372936286326532b132)) = box12112_0_gram154_run0 := by decide +kernel

private theorem box12112_0_gram154_run : box12112_0_gram153_left.bind (run row12112Orientation.signs 19 0x9286927686b376b37683b873b3729271b321b1a5a1949183b563b263b372936286326532b132) = box12112_0_gram154_run0 :=
  box12112_0_gram154_run0_eq

def box12112_0_gram154 : Tree 12 := .close 19 0x9286927686b376b37683b873b3729271b321b1a5a1949183b563b263b372936286326532b132
private theorem box12112_0_gram154_checked : box12112_0_gram154.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram153_left = true :=
  Tree.checkToFrom_close_eq box12112_0_gram154_run (by decide +kernel)

private def box12112_0_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram153_right.bind (run row12112Orientation.signs 12 0xb172713272b1b271b1a5a1949183b563b26393626532b132))).map Grid.toRows)
private def box12112_0_gram155_run0 : Option (Grid 12) := box12112_0_gram155_run0Rows.map Grid.ofRows
private theorem box12112_0_gram155_run0_eq : (box12112_0_gram153_right.bind (run row12112Orientation.signs 12 0xb172713272b1b271b1a5a1949183b563b26393626532b132)) = box12112_0_gram155_run0 := by decide +kernel

private theorem box12112_0_gram155_run : box12112_0_gram153_right.bind (run row12112Orientation.signs 12 0xb172713272b1b271b1a5a1949183b563b26393626532b132) = box12112_0_gram155_run0 :=
  box12112_0_gram155_run0_eq

def box12112_0_gram155 : Tree 12 := .close 12 0xb172713272b1b271b1a5a1949183b563b26393626532b132
private theorem box12112_0_gram155_checked : box12112_0_gram155.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram153_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram155_run (by decide +kernel)

def box12112_0_gram153 : Tree 12 := .split 27 0xb263b372b263b372b263b372b263b372b263b372b263b3727132b296728372639271b165768372839183865265328132613251322130 3 6 (-27005256174174) box12112_0_gram154 box12112_0_gram155
private theorem box12112_0_gram153_checked : box12112_0_gram153.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram152_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram153_run box12112_0_gram153_left_eq box12112_0_gram153_right_eq box12112_0_gram154_checked box12112_0_gram155_checked

private def box12112_0_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram152_right.bind (run row12112Orientation.signs 32 0x6198819691866194918381638690648080639082936290528690928680639071869090527032907190217285869295829562703292717521728391837263815286326532813261325132603250322130))).map Grid.toRows)
private def box12112_0_gram156_run0 : Option (Grid 12) := box12112_0_gram156_run0Rows.map Grid.ofRows
private theorem box12112_0_gram156_run0_eq : (box12112_0_gram152_right.bind (run row12112Orientation.signs 32 0x6198819691866194918381638690648080639082936290528690928680639071869090527032907190217285869295829562703292717521728391837263815286326532813261325132603250322130)) = box12112_0_gram156_run0 := by decide +kernel

private def box12112_0_gram156_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram156_run0.bind (run row12112Orientation.signs 8 0x61988196918661949183816386906480))).map Grid.toRows)
private def box12112_0_gram156_run32 : Option (Grid 12) := box12112_0_gram156_run32Rows.map Grid.ofRows
private theorem box12112_0_gram156_run32_eq : (box12112_0_gram156_run0.bind (run row12112Orientation.signs 8 0x61988196918661949183816386906480)) = box12112_0_gram156_run32 := by decide +kernel

private theorem box12112_0_gram156_run : box12112_0_gram152_right.bind (run row12112Orientation.signs 40 0x6198819691866194918381638690648080639082936290528690928680639071869090527032907190217285869295829562703292717521728391837263815286326532813261325132603250322130) = box12112_0_gram156_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0x6198819691866194918381638690648080639082936290528690928680639071869090527032907190217285869295829562703292717521728391837263815286326532813261325132603250322130 box12112_0_gram156_run0_eq (box12112_0_gram156_run32_eq)

def box12112_0_gram156 : Tree 12 := .close 40 0x6198819691866194918381638690648080639082936290528690928680639071869090527032907190217285869295829562703292717521728391837263815286326532813261325132603250322130
private theorem box12112_0_gram156_checked : box12112_0_gram156.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram152_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram156_run (by decide +kernel)

def box12112_0_gram152 : Tree 12 := .split 0 0x0 2 3 (61338286135015) box12112_0_gram153 box12112_0_gram156
private theorem box12112_0_gram152_checked : box12112_0_gram152.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram148_right = true :=
  Tree.checkToFrom_split_eq box12112_0_gram152_run box12112_0_gram152_left_eq box12112_0_gram152_right_eq box12112_0_gram153_checked box12112_0_gram156_checked

def box12112_0_gram148 : Tree 12 := .split 2 0x72639362 2 8 (-132586579960204) box12112_0_gram149 box12112_0_gram152
private theorem box12112_0_gram148_checked : box12112_0_gram148.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram147_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram148_run box12112_0_gram148_left_eq box12112_0_gram148_right_eq box12112_0_gram149_checked box12112_0_gram152_checked

private def box12112_0_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram147_right.bind (run row12112Orientation.signs 1 0x9362))).map Grid.toRows)
private def box12112_0_gram157_run0 : Option (Grid 12) := box12112_0_gram157_run0Rows.map Grid.ofRows
private theorem box12112_0_gram157_run0_eq : (box12112_0_gram147_right.bind (run row12112Orientation.signs 1 0x9362)) = box12112_0_gram157_run0 := by decide +kernel

private theorem box12112_0_gram157_run : box12112_0_gram147_right.bind (run row12112Orientation.signs 1 0x9362) = box12112_0_gram157_run0 :=
  box12112_0_gram157_run0_eq

private def box12112_0_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram157_run0 0 0 2 8 (-132586579960204) false).map Grid.toRows)
private def box12112_0_gram157_left : Option (Grid 12) := box12112_0_gram157_leftRows.map Grid.ofRows
private theorem box12112_0_gram157_left_eq : splitChild? row12112Orientation.signs box12112_0_gram157_run0 0 0 2 8 (-132586579960204) false = box12112_0_gram157_left := by decide +kernel

private def box12112_0_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram157_run0 0 0 2 8 (-132586579960204) true).map Grid.toRows)
private def box12112_0_gram157_right : Option (Grid 12) := box12112_0_gram157_rightRows.map Grid.ofRows
private theorem box12112_0_gram157_right_eq : splitChild? row12112Orientation.signs box12112_0_gram157_run0 0 0 2 8 (-132586579960204) true = box12112_0_gram157_right := by decide +kernel

private def box12112_0_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram157_left.bind (run row12112Orientation.signs 7 0x7285752172857521728391838132))).map Grid.toRows)
private def box12112_0_gram158_run0 : Option (Grid 12) := box12112_0_gram158_run0Rows.map Grid.ofRows
private theorem box12112_0_gram158_run0_eq : (box12112_0_gram157_left.bind (run row12112Orientation.signs 7 0x7285752172857521728391838132)) = box12112_0_gram158_run0 := by decide +kernel

private theorem box12112_0_gram158_run : box12112_0_gram157_left.bind (run row12112Orientation.signs 7 0x7285752172857521728391838132) = box12112_0_gram158_run0 :=
  box12112_0_gram158_run0_eq

private def box12112_0_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram158_run0 0 0 2 3 (61338286135015) false).map Grid.toRows)
private def box12112_0_gram158_left : Option (Grid 12) := box12112_0_gram158_leftRows.map Grid.ofRows
private theorem box12112_0_gram158_left_eq : splitChild? row12112Orientation.signs box12112_0_gram158_run0 0 0 2 3 (61338286135015) false = box12112_0_gram158_left := by decide +kernel

private def box12112_0_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram158_run0 0 0 2 3 (61338286135015) true).map Grid.toRows)
private def box12112_0_gram158_right : Option (Grid 12) := box12112_0_gram158_rightRows.map Grid.ofRows
private theorem box12112_0_gram158_right_eq : splitChild? row12112Orientation.signs box12112_0_gram158_run0 0 0 2 3 (61338286135015) true = box12112_0_gram158_right := by decide +kernel

private def box12112_0_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram158_left.bind (run row12112Orientation.signs 32 0x21b7b1a5b563b2637263b372a172653271325132a251b3215386b1a57683b563b2637263b372b172a172713286907683b2637263806390718690b3767683806370329071a25186907285753271327032907172857532713270327285b165a194728391839362906286528052863275326532813261325132603250322130))).map Grid.toRows)
private def box12112_0_gram159_run0 : Option (Grid 12) := box12112_0_gram159_run0Rows.map Grid.ofRows
private theorem box12112_0_gram159_run0_eq : (box12112_0_gram158_left.bind (run row12112Orientation.signs 32 0x21b7b1a5b563b2637263b372a172653271325132a251b3215386b1a57683b563b2637263b372b172a172713286907683b2637263806390718690b3767683806370329071a25186907285753271327032907172857532713270327285b165a194728391839362906286528052863275326532813261325132603250322130)) = box12112_0_gram159_run0 := by decide +kernel

private def box12112_0_gram159_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram159_run0.bind (run row12112Orientation.signs 31 0x21b7b1a5b563b2637263b372a172653271325132a251b3215386b1a57683b563b2637263b372b172a172713286907683b2637263806390718690b3767683))).map Grid.toRows)
private def box12112_0_gram159_run32 : Option (Grid 12) := box12112_0_gram159_run32Rows.map Grid.ofRows
private theorem box12112_0_gram159_run32_eq : (box12112_0_gram159_run0.bind (run row12112Orientation.signs 31 0x21b7b1a5b563b2637263b372a172653271325132a251b3215386b1a57683b563b2637263b372b172a172713286907683b2637263806390718690b3767683)) = box12112_0_gram159_run32 := by decide +kernel

private theorem box12112_0_gram159_run : box12112_0_gram158_left.bind (run row12112Orientation.signs 63 0x21b7b1a5b563b2637263b372a172653271325132a251b3215386b1a57683b563b2637263b372b172a172713286907683b2637263806390718690b3767683806370329071a25186907285753271327032907172857532713270327285b165a194728391839362906286528052863275326532813261325132603250322130) = box12112_0_gram159_run32 :=
  run_from_eq row12112Orientation.signs 32 31 0x21b7b1a5b563b2637263b372a172653271325132a251b3215386b1a57683b563b2637263b372b172a172713286907683b2637263806390718690b3767683806370329071a25186907285753271327032907172857532713270327285b165a194728391839362906286528052863275326532813261325132603250322130 box12112_0_gram159_run0_eq (box12112_0_gram159_run32_eq)

def box12112_0_gram159 : Tree 12 := .close 63 0x21b7b1a5b563b2637263b372a172653271325132a251b3215386b1a57683b563b2637263b372b172a172713286907683b2637263806390718690b3767683806370329071a25186907285753271327032907172857532713270327285b165a194728391839362906286528052863275326532813261325132603250322130
private theorem box12112_0_gram159_checked : box12112_0_gram159.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram158_left = true :=
  Tree.checkToFrom_close_eq box12112_0_gram159_run (by decide +kernel)

private def box12112_0_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram158_right.bind (run row12112Orientation.signs 15 0x632121303298619882969286918386929362815286328132613292712130))).map Grid.toRows)
private def box12112_0_gram160_run0 : Option (Grid 12) := box12112_0_gram160_run0Rows.map Grid.ofRows
private theorem box12112_0_gram160_run0_eq : (box12112_0_gram158_right.bind (run row12112Orientation.signs 15 0x632121303298619882969286918386929362815286328132613292712130)) = box12112_0_gram160_run0 := by decide +kernel

private theorem box12112_0_gram160_run : box12112_0_gram158_right.bind (run row12112Orientation.signs 15 0x632121303298619882969286918386929362815286328132613292712130) = box12112_0_gram160_run0 :=
  box12112_0_gram160_run0_eq

def box12112_0_gram160 : Tree 12 := .close 15 0x632121303298619882969286918386929362815286328132613292712130
private theorem box12112_0_gram160_checked : box12112_0_gram160.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram158_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram160_run (by decide +kernel)

def box12112_0_gram158 : Tree 12 := .split 7 0x7285752172857521728391838132 2 3 (61338286135015) box12112_0_gram159 box12112_0_gram160
private theorem box12112_0_gram158_checked : box12112_0_gram158.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram157_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram158_run box12112_0_gram158_left_eq box12112_0_gram158_right_eq box12112_0_gram159_checked box12112_0_gram160_checked

private theorem box12112_0_gram161_run : box12112_0_gram157_right.bind (run row12112Orientation.signs 0 0x0) = box12112_0_gram157_right :=
  run_from_zero row12112Orientation.signs 0 box12112_0_gram157_right

private def box12112_0_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram157_right 0 0 2 3 (61338286135015) false).map Grid.toRows)
private def box12112_0_gram161_left : Option (Grid 12) := box12112_0_gram161_leftRows.map Grid.ofRows
private theorem box12112_0_gram161_left_eq : splitChild? row12112Orientation.signs box12112_0_gram157_right 0 0 2 3 (61338286135015) false = box12112_0_gram161_left := by decide +kernel

private def box12112_0_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram157_right 0 0 2 3 (61338286135015) true).map Grid.toRows)
private def box12112_0_gram161_right : Option (Grid 12) := box12112_0_gram161_rightRows.map Grid.ofRows
private theorem box12112_0_gram161_right_eq : splitChild? row12112Orientation.signs box12112_0_gram157_right 0 0 2 3 (61338286135015) true = box12112_0_gram161_right := by decide +kernel

private def box12112_0_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram161_left.bind (run row12112Orientation.signs 32 0xb196b986b1a591a486b3b983b873b563b372a152a2b1b821b321b1a5b563b263b372b172b263b3727132a19472837263918286328132b1657683b263865281526532613251322130))).map Grid.toRows)
private def box12112_0_gram162_run0 : Option (Grid 12) := box12112_0_gram162_run0Rows.map Grid.ofRows
private theorem box12112_0_gram162_run0_eq : (box12112_0_gram161_left.bind (run row12112Orientation.signs 32 0xb196b986b1a591a486b3b983b873b563b372a152a2b1b821b321b1a5b563b263b372b172b263b3727132a19472837263918286328132b1657683b263865281526532613251322130)) = box12112_0_gram162_run0 := by decide +kernel

private def box12112_0_gram162_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram162_run0.bind (run row12112Orientation.signs 4 0xb196b986b1a591a4))).map Grid.toRows)
private def box12112_0_gram162_run32 : Option (Grid 12) := box12112_0_gram162_run32Rows.map Grid.ofRows
private theorem box12112_0_gram162_run32_eq : (box12112_0_gram162_run0.bind (run row12112Orientation.signs 4 0xb196b986b1a591a4)) = box12112_0_gram162_run32 := by decide +kernel

private theorem box12112_0_gram162_run : box12112_0_gram161_left.bind (run row12112Orientation.signs 36 0xb196b986b1a591a486b3b983b873b563b372a152a2b1b821b321b1a5b563b263b372b172b263b3727132a19472837263918286328132b1657683b263865281526532613251322130) = box12112_0_gram162_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0xb196b986b1a591a486b3b983b873b563b372a152a2b1b821b321b1a5b563b263b372b172b263b3727132a19472837263918286328132b1657683b263865281526532613251322130 box12112_0_gram162_run0_eq (box12112_0_gram162_run32_eq)

def box12112_0_gram162 : Tree 12 := .close 36 0xb196b986b1a591a486b3b983b873b563b372a152a2b1b821b321b1a5b563b263b372b172b263b3727132a19472837263918286328132b1657683b263865281526532613251322130
private theorem box12112_0_gram162_checked : box12112_0_gram162.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram161_left = true :=
  Tree.checkToFrom_close_eq box12112_0_gram162_run (by decide +kernel)

private def box12112_0_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram161_right.bind (run row12112Orientation.signs 32 0x806371327032907186907263806371327032869076839071869072638063713270329071869076837263806371327032869076837263806386907683806386909071703272857521728391839362b1629062865286326532813261325132603272302130))).map Grid.toRows)
private def box12112_0_gram163_run0 : Option (Grid 12) := box12112_0_gram163_run0Rows.map Grid.ofRows
private theorem box12112_0_gram163_run0_eq : (box12112_0_gram161_right.bind (run row12112Orientation.signs 32 0x806371327032907186907263806371327032869076839071869072638063713270329071869076837263806371327032869076837263806386907683806386909071703272857521728391839362b1629062865286326532813261325132603272302130)) = box12112_0_gram163_run0 := by decide +kernel

private def box12112_0_gram163_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram163_run0.bind (run row12112Orientation.signs 18 0x806371327032907186907263806371327032869076839071869072638063713270329071))).map Grid.toRows)
private def box12112_0_gram163_run32 : Option (Grid 12) := box12112_0_gram163_run32Rows.map Grid.ofRows
private theorem box12112_0_gram163_run32_eq : (box12112_0_gram163_run0.bind (run row12112Orientation.signs 18 0x806371327032907186907263806371327032869076839071869072638063713270329071)) = box12112_0_gram163_run32 := by decide +kernel

private theorem box12112_0_gram163_run : box12112_0_gram161_right.bind (run row12112Orientation.signs 50 0x806371327032907186907263806371327032869076839071869072638063713270329071869076837263806371327032869076837263806386907683806386909071703272857521728391839362b1629062865286326532813261325132603272302130) = box12112_0_gram163_run32 :=
  run_from_eq row12112Orientation.signs 32 18 0x806371327032907186907263806371327032869076839071869072638063713270329071869076837263806371327032869076837263806386907683806386909071703272857521728391839362b1629062865286326532813261325132603272302130 box12112_0_gram163_run0_eq (box12112_0_gram163_run32_eq)

private def box12112_0_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram163_run32 0 0 3 6 (-2691797514579) false).map Grid.toRows)
private def box12112_0_gram163_left : Option (Grid 12) := box12112_0_gram163_leftRows.map Grid.ofRows
private theorem box12112_0_gram163_left_eq : splitChild? row12112Orientation.signs box12112_0_gram163_run32 0 0 3 6 (-2691797514579) false = box12112_0_gram163_left := by decide +kernel

private def box12112_0_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram163_run32 0 0 3 6 (-2691797514579) true).map Grid.toRows)
private def box12112_0_gram163_right : Option (Grid 12) := box12112_0_gram163_rightRows.map Grid.ofRows
private theorem box12112_0_gram163_right_eq : splitChild? row12112Orientation.signs box12112_0_gram163_run32 0 0 3 6 (-2691797514579) true = box12112_0_gram163_right := by decide +kernel

private def box12112_0_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram163_left.bind (run row12112Orientation.signs 25 0x21b772b6b1a57683b563b263658265327132513286905386b376a19476839183726380636582936290628632603290718690))).map Grid.toRows)
private def box12112_0_gram164_run0 : Option (Grid 12) := box12112_0_gram164_run0Rows.map Grid.ofRows
private theorem box12112_0_gram164_run0_eq : (box12112_0_gram163_left.bind (run row12112Orientation.signs 25 0x21b772b6b1a57683b563b263658265327132513286905386b376a19476839183726380636582936290628632603290718690)) = box12112_0_gram164_run0 := by decide +kernel

private theorem box12112_0_gram164_run : box12112_0_gram163_left.bind (run row12112Orientation.signs 25 0x21b772b6b1a57683b563b263658265327132513286905386b376a19476839183726380636582936290628632603290718690) = box12112_0_gram164_run0 :=
  box12112_0_gram164_run0_eq

def box12112_0_gram164 : Tree 12 := .close 25 0x21b772b6b1a57683b563b263658265327132513286905386b376a19476839183726380636582936290628632603290718690
private theorem box12112_0_gram164_checked : box12112_0_gram164.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram163_left = true :=
  Tree.checkToFrom_close_eq box12112_0_gram164_run (by decide +kernel)

private def box12112_0_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram163_right.bind (run row12112Orientation.signs 27 0xb1a5b563b372b172653271325132b3215386b1a5b563b2637263b1328690b376a19476839183b2638063936290626532603290718690))).map Grid.toRows)
private def box12112_0_gram165_run0 : Option (Grid 12) := box12112_0_gram165_run0Rows.map Grid.ofRows
private theorem box12112_0_gram165_run0_eq : (box12112_0_gram163_right.bind (run row12112Orientation.signs 27 0xb1a5b563b372b172653271325132b3215386b1a5b563b2637263b1328690b376a19476839183b2638063936290626532603290718690)) = box12112_0_gram165_run0 := by decide +kernel

private theorem box12112_0_gram165_run : box12112_0_gram163_right.bind (run row12112Orientation.signs 27 0xb1a5b563b372b172653271325132b3215386b1a5b563b2637263b1328690b376a19476839183b2638063936290626532603290718690) = box12112_0_gram165_run0 :=
  box12112_0_gram165_run0_eq

def box12112_0_gram165 : Tree 12 := .close 27 0xb1a5b563b372b172653271325132b3215386b1a5b563b2637263b1328690b376a19476839183b2638063936290626532603290718690
private theorem box12112_0_gram165_checked : box12112_0_gram165.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram163_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram165_run (by decide +kernel)

def box12112_0_gram163 : Tree 12 := .split 50 0x806371327032907186907263806371327032869076839071869072638063713270329071869076837263806371327032869076837263806386907683806386909071703272857521728391839362b1629062865286326532813261325132603272302130 3 6 (-2691797514579) box12112_0_gram164 box12112_0_gram165
private theorem box12112_0_gram163_checked : box12112_0_gram163.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram161_right = true :=
  Tree.checkToFrom_split_eq box12112_0_gram163_run box12112_0_gram163_left_eq box12112_0_gram163_right_eq box12112_0_gram164_checked box12112_0_gram165_checked

def box12112_0_gram161 : Tree 12 := .split 0 0x0 2 3 (61338286135015) box12112_0_gram162 box12112_0_gram163
private theorem box12112_0_gram161_checked : box12112_0_gram161.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram157_right = true :=
  Tree.checkToFrom_split_eq box12112_0_gram161_run box12112_0_gram161_left_eq box12112_0_gram161_right_eq box12112_0_gram162_checked box12112_0_gram163_checked

def box12112_0_gram157 : Tree 12 := .split 1 0x9362 2 8 (-132586579960204) box12112_0_gram158 box12112_0_gram161
private theorem box12112_0_gram157_checked : box12112_0_gram157.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram147_right = true :=
  Tree.checkToFrom_split_eq box12112_0_gram157_run box12112_0_gram157_left_eq box12112_0_gram157_right_eq box12112_0_gram158_checked box12112_0_gram161_checked

def box12112_0_gram147 : Tree 12 := .split 9 0x513292715120728350636532603272302130 3 6 (-14848526844376) box12112_0_gram148 box12112_0_gram157
theorem box12112_0_gram147_checked : box12112_0_gram147.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram131_right = true :=
  Tree.checkToFrom_split_eq box12112_0_gram147_run box12112_0_gram147_left_eq box12112_0_gram147_right_eq box12112_0_gram148_checked box12112_0_gram157_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
