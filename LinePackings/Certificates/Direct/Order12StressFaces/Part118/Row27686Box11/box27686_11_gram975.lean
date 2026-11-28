module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

/-! # Gram checks for row 27686 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_11_gram975_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram974_left.bind (run row27686Orientation.signs 6 0xa97450734371973175317031))).map Grid.toRows)
private def box27686_11_gram975_run0 : Option (Grid 12) := box27686_11_gram975_run0Rows.map Grid.ofRows
private theorem box27686_11_gram975_run0_eq : (box27686_11_gram974_left.bind (run row27686Orientation.signs 6 0xa97450734371973175317031)) = box27686_11_gram975_run0 := by decide +kernel

private theorem box27686_11_gram975_run : box27686_11_gram974_left.bind (run row27686Orientation.signs 6 0xa97450734371973175317031) = box27686_11_gram975_run0 :=
  box27686_11_gram975_run0_eq

private def box27686_11_gram975_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram975_run0 0 0 1 10 (136074157382387) false).map Grid.toRows)
private def box27686_11_gram975_left : Option (Grid 12) := box27686_11_gram975_leftRows.map Grid.ofRows
private theorem box27686_11_gram975_left_eq : splitChild? row27686Orientation.signs box27686_11_gram975_run0 0 0 1 10 (136074157382387) false = box27686_11_gram975_left := by decide +kernel

private def box27686_11_gram975_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram975_run0 0 0 1 10 (136074157382387) true).map Grid.toRows)
private def box27686_11_gram975_right : Option (Grid 12) := box27686_11_gram975_rightRows.map Grid.ofRows
private theorem box27686_11_gram975_right_eq : splitChild? row27686Orientation.signs box27686_11_gram975_run0 0 0 1 10 (136074157382387) true = box27686_11_gram975_right := by decide +kernel

private def box27686_11_gram976_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram975_left.bind (run row27686Orientation.signs 7 0xa34140314351547175a1a471a051))).map Grid.toRows)
private def box27686_11_gram976_run0 : Option (Grid 12) := box27686_11_gram976_run0Rows.map Grid.ofRows
private theorem box27686_11_gram976_run0_eq : (box27686_11_gram975_left.bind (run row27686Orientation.signs 7 0xa34140314351547175a1a471a051)) = box27686_11_gram976_run0 := by decide +kernel

private theorem box27686_11_gram976_run : box27686_11_gram975_left.bind (run row27686Orientation.signs 7 0xa34140314351547175a1a471a051) = box27686_11_gram976_run0 :=
  box27686_11_gram976_run0_eq

private def box27686_11_gram976_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram976_run0 0 0 3 7 (73918615040905) false).map Grid.toRows)
private def box27686_11_gram976_left : Option (Grid 12) := box27686_11_gram976_leftRows.map Grid.ofRows
private theorem box27686_11_gram976_left_eq : splitChild? row27686Orientation.signs box27686_11_gram976_run0 0 0 3 7 (73918615040905) false = box27686_11_gram976_left := by decide +kernel

private def box27686_11_gram976_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram976_run0 0 0 3 7 (73918615040905) true).map Grid.toRows)
private def box27686_11_gram976_right : Option (Grid 12) := box27686_11_gram976_rightRows.map Grid.ofRows
private theorem box27686_11_gram976_right_eq : splitChild? row27686Orientation.signs box27686_11_gram976_run0 0 0 3 7 (73918615040905) true = box27686_11_gram976_right := by decide +kernel

private def box27686_11_gram977_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram976_left.bind (run row27686Orientation.signs 32 0x93a8a398a34198a0a490a980a94090a880a4a084807387a084a0849098408493a983807387a084a0983084a58573807387a0a9408073543187a0a07380737031))).map Grid.toRows)
private def box27686_11_gram977_run0 : Option (Grid 12) := box27686_11_gram977_run0Rows.map Grid.ofRows
private theorem box27686_11_gram977_run0_eq : (box27686_11_gram976_left.bind (run row27686Orientation.signs 32 0x93a8a398a34198a0a490a980a94090a880a4a084807387a084a0849098408493a983807387a084a0983084a58573807387a0a9408073543187a0a07380737031)) = box27686_11_gram977_run0 := by decide +kernel

private theorem box27686_11_gram977_run : box27686_11_gram976_left.bind (run row27686Orientation.signs 32 0x93a8a398a34198a0a490a980a94090a880a4a084807387a084a0849098408493a983807387a084a0983084a58573807387a0a9408073543187a0a07380737031) = box27686_11_gram977_run0 :=
  box27686_11_gram977_run0_eq

def box27686_11_gram977 : Tree 12 := .close 32 0x93a8a398a34198a0a490a980a94090a880a4a084807387a084a0849098408493a983807387a084a0983084a58573807387a0a9408073543187a0a07380737031
private theorem box27686_11_gram977_checked : box27686_11_gram977.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram976_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram977_run (by decide +kernel)

private def box27686_11_gram978_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram976_right.bind (run row27686Orientation.signs 28 0xa084807487a3a4938493a9838043a47143717031403198a084a0a940984084a771a5a375a1758493a983a073807353714371873175317031))).map Grid.toRows)
private def box27686_11_gram978_run0 : Option (Grid 12) := box27686_11_gram978_run0Rows.map Grid.ofRows
private theorem box27686_11_gram978_run0_eq : (box27686_11_gram976_right.bind (run row27686Orientation.signs 28 0xa084807487a3a4938493a9838043a47143717031403198a084a0a940984084a771a5a375a1758493a983a073807353714371873175317031)) = box27686_11_gram978_run0 := by decide +kernel

private theorem box27686_11_gram978_run : box27686_11_gram976_right.bind (run row27686Orientation.signs 28 0xa084807487a3a4938493a9838043a47143717031403198a084a0a940984084a771a5a375a1758493a983a073807353714371873175317031) = box27686_11_gram978_run0 :=
  box27686_11_gram978_run0_eq

def box27686_11_gram978 : Tree 12 := .close 28 0xa084807487a3a4938493a9838043a47143717031403198a084a0a940984084a771a5a375a1758493a983a073807353714371873175317031
private theorem box27686_11_gram978_checked : box27686_11_gram978.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram976_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram978_run (by decide +kernel)

def box27686_11_gram976 : Tree 12 := .split 7 0xa34140314351547175a1a471a051 3 7 (73918615040905) box27686_11_gram977 box27686_11_gram978
private theorem box27686_11_gram976_checked : box27686_11_gram976.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram975_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram976_run box27686_11_gram976_left_eq box27686_11_gram976_right_eq box27686_11_gram977_checked box27686_11_gram978_checked

private def box27686_11_gram979_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram975_right.bind (run row27686Orientation.signs 5 0x753171a575a1753171a5))).map Grid.toRows)
private def box27686_11_gram979_run0 : Option (Grid 12) := box27686_11_gram979_run0Rows.map Grid.ofRows
private theorem box27686_11_gram979_run0_eq : (box27686_11_gram975_right.bind (run row27686Orientation.signs 5 0x753171a575a1753171a5)) = box27686_11_gram979_run0 := by decide +kernel

private theorem box27686_11_gram979_run : box27686_11_gram975_right.bind (run row27686Orientation.signs 5 0x753171a575a1753171a5) = box27686_11_gram979_run0 :=
  box27686_11_gram979_run0_eq

def box27686_11_gram979 : Tree 12 := .close 5 0x753171a575a1753171a5
private theorem box27686_11_gram979_checked : box27686_11_gram979.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram975_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram979_run (by decide +kernel)

def box27686_11_gram975 : Tree 12 := .split 6 0xa97450734371973175317031 1 10 (136074157382387) box27686_11_gram976 box27686_11_gram979
theorem box27686_11_gram975_checked : box27686_11_gram975.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram974_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram975_run box27686_11_gram975_left_eq box27686_11_gram975_right_eq box27686_11_gram976_checked box27686_11_gram979_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
