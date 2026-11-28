module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box03.Bounds

/-! # Gram checks for row 18909 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_3_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram190_left.bind (run row18909Orientation.signs 2 0xa9519251))).map Grid.toRows)
private def box18909_3_gram191_run0 : Option (Grid 12) := box18909_3_gram191_run0Rows.map Grid.ofRows
private theorem box18909_3_gram191_run0_eq : (box18909_3_gram190_left.bind (run row18909Orientation.signs 2 0xa9519251)) = box18909_3_gram191_run0 := by decide +kernel

private theorem box18909_3_gram191_run : box18909_3_gram190_left.bind (run row18909Orientation.signs 2 0xa9519251) = box18909_3_gram191_run0 :=
  box18909_3_gram191_run0_eq

private def box18909_3_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram191_run0 0 0 3 9 (-71531944920555) false).map Grid.toRows)
private def box18909_3_gram191_left : Option (Grid 12) := box18909_3_gram191_leftRows.map Grid.ofRows
private theorem box18909_3_gram191_left_eq : splitChild? row18909Orientation.signs box18909_3_gram191_run0 0 0 3 9 (-71531944920555) false = box18909_3_gram191_left := by decide +kernel

private def box18909_3_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram191_run0 0 0 3 9 (-71531944920555) true).map Grid.toRows)
private def box18909_3_gram191_right : Option (Grid 12) := box18909_3_gram191_rightRows.map Grid.ofRows
private theorem box18909_3_gram191_right_eq : splitChild? row18909Orientation.signs box18909_3_gram191_run0 0 0 3 9 (-71531944920555) true = box18909_3_gram191_right := by decide +kernel

private def box18909_3_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram191_left.bind (run row18909Orientation.signs 1 0x9532))).map Grid.toRows)
private def box18909_3_gram192_run0 : Option (Grid 12) := box18909_3_gram192_run0Rows.map Grid.ofRows
private theorem box18909_3_gram192_run0_eq : (box18909_3_gram191_left.bind (run row18909Orientation.signs 1 0x9532)) = box18909_3_gram192_run0 := by decide +kernel

private theorem box18909_3_gram192_run : box18909_3_gram191_left.bind (run row18909Orientation.signs 1 0x9532) = box18909_3_gram192_run0 :=
  box18909_3_gram192_run0_eq

private def box18909_3_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram192_run0 0 0 5 9 (162644466103313) false).map Grid.toRows)
private def box18909_3_gram192_left : Option (Grid 12) := box18909_3_gram192_leftRows.map Grid.ofRows
private theorem box18909_3_gram192_left_eq : splitChild? row18909Orientation.signs box18909_3_gram192_run0 0 0 5 9 (162644466103313) false = box18909_3_gram192_left := by decide +kernel

private def box18909_3_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram192_run0 0 0 5 9 (162644466103313) true).map Grid.toRows)
private def box18909_3_gram192_right : Option (Grid 12) := box18909_3_gram192_rightRows.map Grid.ofRows
private theorem box18909_3_gram192_right_eq : splitChild? row18909Orientation.signs box18909_3_gram192_run0 0 0 5 9 (162644466103313) true = box18909_3_gram192_right := by decide +kernel

private def box18909_3_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram192_left.bind (run row18909Orientation.signs 15 0x5021213032a5a293a953a397a971a951a195a971a951a195a971a951a195))).map Grid.toRows)
private def box18909_3_gram193_run0 : Option (Grid 12) := box18909_3_gram193_run0Rows.map Grid.ofRows
private theorem box18909_3_gram193_run0_eq : (box18909_3_gram192_left.bind (run row18909Orientation.signs 15 0x5021213032a5a293a953a397a971a951a195a971a951a195a971a951a195)) = box18909_3_gram193_run0 := by decide +kernel

private theorem box18909_3_gram193_run : box18909_3_gram192_left.bind (run row18909Orientation.signs 15 0x5021213032a5a293a953a397a971a951a195a971a951a195a971a951a195) = box18909_3_gram193_run0 :=
  box18909_3_gram193_run0_eq

def box18909_3_gram193 : Tree 12 := .close 15 0x5021213032a5a293a953a397a971a951a195a971a951a195a971a951a195
private theorem box18909_3_gram193_checked : box18909_3_gram193.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram192_left = true :=
  Tree.checkToFrom_close_eq box18909_3_gram193_run (by decide +kernel)

private def box18909_3_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram192_right.bind (run row18909Orientation.signs 2 0x31202195))).map Grid.toRows)
private def box18909_3_gram194_run0 : Option (Grid 12) := box18909_3_gram194_run0Rows.map Grid.ofRows
private theorem box18909_3_gram194_run0_eq : (box18909_3_gram192_right.bind (run row18909Orientation.signs 2 0x31202195)) = box18909_3_gram194_run0 := by decide +kernel

private theorem box18909_3_gram194_run : box18909_3_gram192_right.bind (run row18909Orientation.signs 2 0x31202195) = box18909_3_gram194_run0 :=
  box18909_3_gram194_run0_eq

def box18909_3_gram194 : Tree 12 := .close 2 0x31202195
private theorem box18909_3_gram194_checked : box18909_3_gram194.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram192_right = true :=
  Tree.checkToFrom_close_eq box18909_3_gram194_run (by decide +kernel)

def box18909_3_gram192 : Tree 12 := .split 1 0x9532 5 9 (162644466103313) box18909_3_gram193 box18909_3_gram194
private theorem box18909_3_gram192_checked : box18909_3_gram192.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram191_left = true :=
  Tree.checkToFrom_split_eq box18909_3_gram192_run box18909_3_gram192_left_eq box18909_3_gram192_right_eq box18909_3_gram193_checked box18909_3_gram194_checked

private def box18909_3_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram191_right.bind (run row18909Orientation.signs 5 0x31202195953232919231))).map Grid.toRows)
private def box18909_3_gram195_run0 : Option (Grid 12) := box18909_3_gram195_run0Rows.map Grid.ofRows
private theorem box18909_3_gram195_run0_eq : (box18909_3_gram191_right.bind (run row18909Orientation.signs 5 0x31202195953232919231)) = box18909_3_gram195_run0 := by decide +kernel

private theorem box18909_3_gram195_run : box18909_3_gram191_right.bind (run row18909Orientation.signs 5 0x31202195953232919231) = box18909_3_gram195_run0 :=
  box18909_3_gram195_run0_eq

def box18909_3_gram195 : Tree 12 := .close 5 0x31202195953232919231
private theorem box18909_3_gram195_checked : box18909_3_gram195.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram191_right = true :=
  Tree.checkToFrom_close_eq box18909_3_gram195_run (by decide +kernel)

def box18909_3_gram191 : Tree 12 := .split 2 0xa9519251 3 9 (-71531944920555) box18909_3_gram192 box18909_3_gram195
theorem box18909_3_gram191_checked : box18909_3_gram191.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram190_left = true :=
  Tree.checkToFrom_split_eq box18909_3_gram191_run box18909_3_gram191_left_eq box18909_3_gram191_right_eq box18909_3_gram192_checked box18909_3_gram195_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
