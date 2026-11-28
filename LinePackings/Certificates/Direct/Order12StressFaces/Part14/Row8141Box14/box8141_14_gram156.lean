module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box14.Bounds

/-! # Gram checks for row 8141 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box8141_14_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram70_right.bind (run row8141Orientation.signs 3 0x76b981975194))).map Grid.toRows)
private def box8141_14_gram156_run0 : Option (Grid 12) := box8141_14_gram156_run0Rows.map Grid.ofRows
private theorem box8141_14_gram156_run0_eq : (box8141_14_gram70_right.bind (run row8141Orientation.signs 3 0x76b981975194)) = box8141_14_gram156_run0 := by decide +kernel

private theorem box8141_14_gram156_run : box8141_14_gram70_right.bind (run row8141Orientation.signs 3 0x76b981975194) = box8141_14_gram156_run0 :=
  box8141_14_gram156_run0_eq

private def box8141_14_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram156_run0 0 0 1 7 (98734912170765) false).map Grid.toRows)
private def box8141_14_gram156_left : Option (Grid 12) := box8141_14_gram156_leftRows.map Grid.ofRows
private theorem box8141_14_gram156_left_eq : splitChild? row8141Orientation.signs box8141_14_gram156_run0 0 0 1 7 (98734912170765) false = box8141_14_gram156_left := by decide +kernel

private def box8141_14_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram156_run0 0 0 1 7 (98734912170765) true).map Grid.toRows)
private def box8141_14_gram156_right : Option (Grid 12) := box8141_14_gram156_rightRows.map Grid.ofRows
private theorem box8141_14_gram156_right_eq : splitChild? row8141Orientation.signs box8141_14_gram156_run0 0 0 1 7 (98734912170765) true = box8141_14_gram156_right := by decide +kernel

private def box8141_14_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram156_left.bind (run row8141Orientation.signs 6 0x321080419071807140717031))).map Grid.toRows)
private def box8141_14_gram157_run0 : Option (Grid 12) := box8141_14_gram157_run0Rows.map Grid.ofRows
private theorem box8141_14_gram157_run0_eq : (box8141_14_gram156_left.bind (run row8141Orientation.signs 6 0x321080419071807140717031)) = box8141_14_gram157_run0 := by decide +kernel

private theorem box8141_14_gram157_run : box8141_14_gram156_left.bind (run row8141Orientation.signs 6 0x321080419071807140717031) = box8141_14_gram157_run0 :=
  box8141_14_gram157_run0_eq

private def box8141_14_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram157_run0 0 0 1 9 (145222526169232) false).map Grid.toRows)
private def box8141_14_gram157_left : Option (Grid 12) := box8141_14_gram157_leftRows.map Grid.ofRows
private theorem box8141_14_gram157_left_eq : splitChild? row8141Orientation.signs box8141_14_gram157_run0 0 0 1 9 (145222526169232) false = box8141_14_gram157_left := by decide +kernel

private def box8141_14_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram157_run0 0 0 1 9 (145222526169232) true).map Grid.toRows)
private def box8141_14_gram157_right : Option (Grid 12) := box8141_14_gram157_rightRows.map Grid.ofRows
private theorem box8141_14_gram157_right_eq : splitChild? row8141Orientation.signs box8141_14_gram157_run0 0 0 1 9 (145222526169232) true = box8141_14_gram157_right := by decide +kernel

private def box8141_14_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram157_left.bind (run row8141Orientation.signs 7 0xb098b062607176b1b19780919031))).map Grid.toRows)
private def box8141_14_gram158_run0 : Option (Grid 12) := box8141_14_gram158_run0Rows.map Grid.ofRows
private theorem box8141_14_gram158_run0_eq : (box8141_14_gram157_left.bind (run row8141Orientation.signs 7 0xb098b062607176b1b19780919031)) = box8141_14_gram158_run0 := by decide +kernel

private theorem box8141_14_gram158_run : box8141_14_gram157_left.bind (run row8141Orientation.signs 7 0xb098b062607176b1b19780919031) = box8141_14_gram158_run0 :=
  box8141_14_gram158_run0_eq

private def box8141_14_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram158_run0 0 0 1 7 (87075487185422) false).map Grid.toRows)
private def box8141_14_gram158_left : Option (Grid 12) := box8141_14_gram158_leftRows.map Grid.ofRows
private theorem box8141_14_gram158_left_eq : splitChild? row8141Orientation.signs box8141_14_gram158_run0 0 0 1 7 (87075487185422) false = box8141_14_gram158_left := by decide +kernel

private def box8141_14_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram158_run0 0 0 1 7 (87075487185422) true).map Grid.toRows)
private def box8141_14_gram158_right : Option (Grid 12) := box8141_14_gram158_rightRows.map Grid.ofRows
private theorem box8141_14_gram158_right_eq : splitChild? row8141Orientation.signs box8141_14_gram158_run0 0 0 1 7 (87075487185422) true = box8141_14_gram158_right := by decide +kernel

private def box8141_14_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram158_left.bind (run row8141Orientation.signs 10 0x90b7b071b194b47051b8b197b071907140717031))).map Grid.toRows)
private def box8141_14_gram159_run0 : Option (Grid 12) := box8141_14_gram159_run0Rows.map Grid.ofRows
private theorem box8141_14_gram159_run0_eq : (box8141_14_gram158_left.bind (run row8141Orientation.signs 10 0x90b7b071b194b47051b8b197b071907140717031)) = box8141_14_gram159_run0 := by decide +kernel

private theorem box8141_14_gram159_run : box8141_14_gram158_left.bind (run row8141Orientation.signs 10 0x90b7b071b194b47051b8b197b071907140717031) = box8141_14_gram159_run0 :=
  box8141_14_gram159_run0_eq

private def box8141_14_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram159_run0 0 0 1 9 (134764822387581) false).map Grid.toRows)
private def box8141_14_gram159_left : Option (Grid 12) := box8141_14_gram159_leftRows.map Grid.ofRows
private theorem box8141_14_gram159_left_eq : splitChild? row8141Orientation.signs box8141_14_gram159_run0 0 0 1 9 (134764822387581) false = box8141_14_gram159_left := by decide +kernel

private def box8141_14_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram159_run0 0 0 1 9 (134764822387581) true).map Grid.toRows)
private def box8141_14_gram159_right : Option (Grid 12) := box8141_14_gram159_rightRows.map Grid.ofRows
private theorem box8141_14_gram159_right_eq : splitChild? row8141Orientation.signs box8141_14_gram159_run0 0 0 1 9 (134764822387581) true = box8141_14_gram159_right := by decide +kernel

private def box8141_14_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram159_left.bind (run row8141Orientation.signs 29 0x219551b292b1b261217072b621b6b2a5a2717261217072b6b2a5a24376b1a471a37172403240a1b8a1b5816443715190b194619496b174915091))).map Grid.toRows)
private def box8141_14_gram160_run0 : Option (Grid 12) := box8141_14_gram160_run0Rows.map Grid.ofRows
private theorem box8141_14_gram160_run0_eq : (box8141_14_gram159_left.bind (run row8141Orientation.signs 29 0x219551b292b1b261217072b621b6b2a5a2717261217072b6b2a5a24376b1a471a37172403240a1b8a1b5816443715190b194619496b174915091)) = box8141_14_gram160_run0 := by decide +kernel

private theorem box8141_14_gram160_run : box8141_14_gram159_left.bind (run row8141Orientation.signs 29 0x219551b292b1b261217072b621b6b2a5a2717261217072b6b2a5a24376b1a471a37172403240a1b8a1b5816443715190b194619496b174915091) = box8141_14_gram160_run0 :=
  box8141_14_gram160_run0_eq

def box8141_14_gram160 : Tree 12 := .close 29 0x219551b292b1b261217072b621b6b2a5a2717261217072b6b2a5a24376b1a471a37172403240a1b8a1b5816443715190b194619496b174915091
private theorem box8141_14_gram160_checked : box8141_14_gram160.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram159_left = true :=
  Tree.checkToFrom_close_eq box8141_14_gram160_run (by decide +kernel)

private def box8141_14_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram159_right.bind (run row8141Orientation.signs 1 0x9071))).map Grid.toRows)
private def box8141_14_gram161_run0 : Option (Grid 12) := box8141_14_gram161_run0Rows.map Grid.ofRows
private theorem box8141_14_gram161_run0_eq : (box8141_14_gram159_right.bind (run row8141Orientation.signs 1 0x9071)) = box8141_14_gram161_run0 := by decide +kernel

private theorem box8141_14_gram161_run : box8141_14_gram159_right.bind (run row8141Orientation.signs 1 0x9071) = box8141_14_gram161_run0 :=
  box8141_14_gram161_run0_eq

def box8141_14_gram161 : Tree 12 := .close 1 0x9071
private theorem box8141_14_gram161_checked : box8141_14_gram161.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram159_right = true :=
  Tree.checkToFrom_close_eq box8141_14_gram161_run (by decide +kernel)

def box8141_14_gram159 : Tree 12 := .split 10 0x90b7b071b194b47051b8b197b071907140717031 1 9 (134764822387581) box8141_14_gram160 box8141_14_gram161
private theorem box8141_14_gram159_checked : box8141_14_gram159.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram158_left = true :=
  Tree.checkToFrom_split_eq box8141_14_gram159_run box8141_14_gram159_left_eq box8141_14_gram159_right_eq box8141_14_gram160_checked box8141_14_gram161_checked

private def box8141_14_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram158_right.bind (run row8141Orientation.signs 1 0x9071))).map Grid.toRows)
private def box8141_14_gram162_run0 : Option (Grid 12) := box8141_14_gram162_run0Rows.map Grid.ofRows
private theorem box8141_14_gram162_run0_eq : (box8141_14_gram158_right.bind (run row8141Orientation.signs 1 0x9071)) = box8141_14_gram162_run0 := by decide +kernel

private theorem box8141_14_gram162_run : box8141_14_gram158_right.bind (run row8141Orientation.signs 1 0x9071) = box8141_14_gram162_run0 :=
  box8141_14_gram162_run0_eq

def box8141_14_gram162 : Tree 12 := .close 1 0x9071
private theorem box8141_14_gram162_checked : box8141_14_gram162.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram158_right = true :=
  Tree.checkToFrom_close_eq box8141_14_gram162_run (by decide +kernel)

def box8141_14_gram158 : Tree 12 := .split 7 0xb098b062607176b1b19780919031 1 7 (87075487185422) box8141_14_gram159 box8141_14_gram162
private theorem box8141_14_gram158_checked : box8141_14_gram158.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram157_left = true :=
  Tree.checkToFrom_split_eq box8141_14_gram158_run box8141_14_gram158_left_eq box8141_14_gram158_right_eq box8141_14_gram159_checked box8141_14_gram162_checked

private def box8141_14_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram157_right.bind (run row8141Orientation.signs 1 0x9071))).map Grid.toRows)
private def box8141_14_gram163_run0 : Option (Grid 12) := box8141_14_gram163_run0Rows.map Grid.ofRows
private theorem box8141_14_gram163_run0_eq : (box8141_14_gram157_right.bind (run row8141Orientation.signs 1 0x9071)) = box8141_14_gram163_run0 := by decide +kernel

private theorem box8141_14_gram163_run : box8141_14_gram157_right.bind (run row8141Orientation.signs 1 0x9071) = box8141_14_gram163_run0 :=
  box8141_14_gram163_run0_eq

def box8141_14_gram163 : Tree 12 := .close 1 0x9071
private theorem box8141_14_gram163_checked : box8141_14_gram163.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram157_right = true :=
  Tree.checkToFrom_close_eq box8141_14_gram163_run (by decide +kernel)

def box8141_14_gram157 : Tree 12 := .split 6 0x321080419071807140717031 1 9 (145222526169232) box8141_14_gram158 box8141_14_gram163
private theorem box8141_14_gram157_checked : box8141_14_gram157.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram156_left = true :=
  Tree.checkToFrom_split_eq box8141_14_gram157_run box8141_14_gram157_left_eq box8141_14_gram157_right_eq box8141_14_gram158_checked box8141_14_gram163_checked

private def box8141_14_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram156_right.bind (run row8141Orientation.signs 1 0x9071))).map Grid.toRows)
private def box8141_14_gram164_run0 : Option (Grid 12) := box8141_14_gram164_run0Rows.map Grid.ofRows
private theorem box8141_14_gram164_run0_eq : (box8141_14_gram156_right.bind (run row8141Orientation.signs 1 0x9071)) = box8141_14_gram164_run0 := by decide +kernel

private theorem box8141_14_gram164_run : box8141_14_gram156_right.bind (run row8141Orientation.signs 1 0x9071) = box8141_14_gram164_run0 :=
  box8141_14_gram164_run0_eq

def box8141_14_gram164 : Tree 12 := .close 1 0x9071
private theorem box8141_14_gram164_checked : box8141_14_gram164.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram156_right = true :=
  Tree.checkToFrom_close_eq box8141_14_gram164_run (by decide +kernel)

def box8141_14_gram156 : Tree 12 := .split 3 0x76b981975194 1 7 (98734912170765) box8141_14_gram157 box8141_14_gram164
theorem box8141_14_gram156_checked : box8141_14_gram156.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram70_right = true :=
  Tree.checkToFrom_split_eq box8141_14_gram156_run box8141_14_gram156_left_eq box8141_14_gram156_right_eq box8141_14_gram157_checked box8141_14_gram164_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
