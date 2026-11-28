module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box01.Bounds

/-! # Gram checks for row 18909 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_1_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram164_left.bind (run row18909Orientation.signs 1 0xa951))).map Grid.toRows)
private def box18909_1_gram165_run0 : Option (Grid 12) := box18909_1_gram165_run0Rows.map Grid.ofRows
private theorem box18909_1_gram165_run0_eq : (box18909_1_gram164_left.bind (run row18909Orientation.signs 1 0xa951)) = box18909_1_gram165_run0 := by decide +kernel

private theorem box18909_1_gram165_run : box18909_1_gram164_left.bind (run row18909Orientation.signs 1 0xa951) = box18909_1_gram165_run0 :=
  box18909_1_gram165_run0_eq

private def box18909_1_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram165_run0 0 0 5 9 (165369952080744) false).map Grid.toRows)
private def box18909_1_gram165_left : Option (Grid 12) := box18909_1_gram165_leftRows.map Grid.ofRows
private theorem box18909_1_gram165_left_eq : splitChild? row18909Orientation.signs box18909_1_gram165_run0 0 0 5 9 (165369952080744) false = box18909_1_gram165_left := by decide +kernel

private def box18909_1_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram165_run0 0 0 5 9 (165369952080744) true).map Grid.toRows)
private def box18909_1_gram165_right : Option (Grid 12) := box18909_1_gram165_rightRows.map Grid.ofRows
private theorem box18909_1_gram165_right_eq : splitChild? row18909Orientation.signs box18909_1_gram165_run0 0 0 5 9 (165369952080744) true = box18909_1_gram165_right := by decide +kernel

private def box18909_1_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram165_left.bind (run row18909Orientation.signs 32 0x925192312130321093a791a52193a352a291a971a95192512130321093a791a5a1952193a352a291a971a9519251932193a791a5a195a352a291a971a951925191a5a195a971a95191a5a195a971a95191a5a195a97191a5a195a971a951a195a971a951a195a971a951a195))).map Grid.toRows)
private def box18909_1_gram166_run0 : Option (Grid 12) := box18909_1_gram166_run0Rows.map Grid.ofRows
private theorem box18909_1_gram166_run0_eq : (box18909_1_gram165_left.bind (run row18909Orientation.signs 32 0x925192312130321093a791a52193a352a291a971a95192512130321093a791a5a1952193a352a291a971a9519251932193a791a5a195a352a291a971a951925191a5a195a971a95191a5a195a971a95191a5a195a97191a5a195a971a951a195a971a951a195a971a951a195)) = box18909_1_gram166_run0 := by decide +kernel

private def box18909_1_gram166_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram166_run0.bind (run row18909Orientation.signs 22 0x925192312130321093a791a52193a352a291a971a95192512130321093a791a5a1952193a352a291a971a951))).map Grid.toRows)
private def box18909_1_gram166_run32 : Option (Grid 12) := box18909_1_gram166_run32Rows.map Grid.ofRows
private theorem box18909_1_gram166_run32_eq : (box18909_1_gram166_run0.bind (run row18909Orientation.signs 22 0x925192312130321093a791a52193a352a291a971a95192512130321093a791a5a1952193a352a291a971a951)) = box18909_1_gram166_run32 := by decide +kernel

private theorem box18909_1_gram166_run : box18909_1_gram165_left.bind (run row18909Orientation.signs 54 0x925192312130321093a791a52193a352a291a971a95192512130321093a791a5a1952193a352a291a971a9519251932193a791a5a195a352a291a971a951925191a5a195a971a95191a5a195a971a95191a5a195a97191a5a195a971a951a195a971a951a195a971a951a195) = box18909_1_gram166_run32 :=
  run_from_eq row18909Orientation.signs 32 22 0x925192312130321093a791a52193a352a291a971a95192512130321093a791a5a1952193a352a291a971a9519251932193a791a5a195a352a291a971a951925191a5a195a971a95191a5a195a971a95191a5a195a97191a5a195a971a951a195a971a951a195a971a951a195 box18909_1_gram166_run0_eq (box18909_1_gram166_run32_eq)

def box18909_1_gram166 : Tree 12 := .close 54 0x925192312130321093a791a52193a352a291a971a95192512130321093a791a5a1952193a352a291a971a9519251932193a791a5a195a352a291a971a951925191a5a195a971a95191a5a195a971a95191a5a195a97191a5a195a971a951a195a971a951a195a971a951a195
private theorem box18909_1_gram166_checked : box18909_1_gram166.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram165_left = true :=
  Tree.checkToFrom_close_eq box18909_1_gram166_run (by decide +kernel)

private def box18909_1_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram165_right.bind (run row18909Orientation.signs 2 0x31202195))).map Grid.toRows)
private def box18909_1_gram167_run0 : Option (Grid 12) := box18909_1_gram167_run0Rows.map Grid.ofRows
private theorem box18909_1_gram167_run0_eq : (box18909_1_gram165_right.bind (run row18909Orientation.signs 2 0x31202195)) = box18909_1_gram167_run0 := by decide +kernel

private theorem box18909_1_gram167_run : box18909_1_gram165_right.bind (run row18909Orientation.signs 2 0x31202195) = box18909_1_gram167_run0 :=
  box18909_1_gram167_run0_eq

def box18909_1_gram167 : Tree 12 := .close 2 0x31202195
private theorem box18909_1_gram167_checked : box18909_1_gram167.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram165_right = true :=
  Tree.checkToFrom_close_eq box18909_1_gram167_run (by decide +kernel)

def box18909_1_gram165 : Tree 12 := .split 1 0xa951 5 9 (165369952080744) box18909_1_gram166 box18909_1_gram167
theorem box18909_1_gram165_checked : box18909_1_gram165.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram164_left = true :=
  Tree.checkToFrom_split_eq box18909_1_gram165_run box18909_1_gram165_left_eq box18909_1_gram165_right_eq box18909_1_gram166_checked box18909_1_gram167_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
