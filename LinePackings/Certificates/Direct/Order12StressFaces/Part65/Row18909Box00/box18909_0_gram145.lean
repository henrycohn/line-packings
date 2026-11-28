module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box00.Bounds

/-! # Gram checks for row 18909 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_0_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram144_left.bind (run row18909Orientation.signs 1 0xa951))).map Grid.toRows)
private def box18909_0_gram145_run0 : Option (Grid 12) := box18909_0_gram145_run0Rows.map Grid.ofRows
private theorem box18909_0_gram145_run0_eq : (box18909_0_gram144_left.bind (run row18909Orientation.signs 1 0xa951)) = box18909_0_gram145_run0 := by decide +kernel

private theorem box18909_0_gram145_run : box18909_0_gram144_left.bind (run row18909Orientation.signs 1 0xa951) = box18909_0_gram145_run0 :=
  box18909_0_gram145_run0_eq

private def box18909_0_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram145_run0 0 0 5 9 (164815265549647) false).map Grid.toRows)
private def box18909_0_gram145_left : Option (Grid 12) := box18909_0_gram145_leftRows.map Grid.ofRows
private theorem box18909_0_gram145_left_eq : splitChild? row18909Orientation.signs box18909_0_gram145_run0 0 0 5 9 (164815265549647) false = box18909_0_gram145_left := by decide +kernel

private def box18909_0_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram145_run0 0 0 5 9 (164815265549647) true).map Grid.toRows)
private def box18909_0_gram145_right : Option (Grid 12) := box18909_0_gram145_rightRows.map Grid.ofRows
private theorem box18909_0_gram145_right_eq : splitChild? row18909Orientation.signs box18909_0_gram145_run0 0 0 5 9 (164815265549647) true = box18909_0_gram145_right := by decide +kernel

private def box18909_0_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram145_left.bind (run row18909Orientation.signs 28 0xa951a19791a5a195a971a95191a5a195a971a95191a5a195a971a951a195a971a95191a5a195a97191a5a195a971a951a195a971a951a195))).map Grid.toRows)
private def box18909_0_gram146_run0 : Option (Grid 12) := box18909_0_gram146_run0Rows.map Grid.ofRows
private theorem box18909_0_gram146_run0_eq : (box18909_0_gram145_left.bind (run row18909Orientation.signs 28 0xa951a19791a5a195a971a95191a5a195a971a95191a5a195a971a951a195a971a95191a5a195a97191a5a195a971a951a195a971a951a195)) = box18909_0_gram146_run0 := by decide +kernel

private theorem box18909_0_gram146_run : box18909_0_gram145_left.bind (run row18909Orientation.signs 28 0xa951a19791a5a195a971a95191a5a195a971a95191a5a195a971a951a195a971a95191a5a195a97191a5a195a971a951a195a971a951a195) = box18909_0_gram146_run0 :=
  box18909_0_gram146_run0_eq

def box18909_0_gram146 : Tree 12 := .close 28 0xa951a19791a5a195a971a95191a5a195a971a95191a5a195a971a951a195a971a95191a5a195a97191a5a195a971a951a195a971a951a195
private theorem box18909_0_gram146_checked : box18909_0_gram146.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram145_left = true :=
  Tree.checkToFrom_close_eq box18909_0_gram146_run (by decide +kernel)

private def box18909_0_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram145_right.bind (run row18909Orientation.signs 5 0x31202195953232919251))).map Grid.toRows)
private def box18909_0_gram147_run0 : Option (Grid 12) := box18909_0_gram147_run0Rows.map Grid.ofRows
private theorem box18909_0_gram147_run0_eq : (box18909_0_gram145_right.bind (run row18909Orientation.signs 5 0x31202195953232919251)) = box18909_0_gram147_run0 := by decide +kernel

private theorem box18909_0_gram147_run : box18909_0_gram145_right.bind (run row18909Orientation.signs 5 0x31202195953232919251) = box18909_0_gram147_run0 :=
  box18909_0_gram147_run0_eq

def box18909_0_gram147 : Tree 12 := .close 5 0x31202195953232919251
private theorem box18909_0_gram147_checked : box18909_0_gram147.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram145_right = true :=
  Tree.checkToFrom_close_eq box18909_0_gram147_run (by decide +kernel)

def box18909_0_gram145 : Tree 12 := .split 1 0xa951 5 9 (164815265549647) box18909_0_gram146 box18909_0_gram147
theorem box18909_0_gram145_checked : box18909_0_gram145.checkToFrom row18909Orientation.signs (fun _ => false) box18909_0_gram144_left = true :=
  Tree.checkToFrom_split_eq box18909_0_gram145_run box18909_0_gram145_left_eq box18909_0_gram145_right_eq box18909_0_gram146_checked box18909_0_gram147_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
