module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

/-! # Gram checks for row 27686 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_24_gram1173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1172_left.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_24_gram1173_run0 : Option (Grid 12) := box27686_24_gram1173_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1173_run0_eq : (box27686_24_gram1172_left.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_24_gram1173_run0 := by decide +kernel

private theorem box27686_24_gram1173_run : box27686_24_gram1172_left.bind (run row27686Orientation.signs 2 0x84717031) = box27686_24_gram1173_run0 :=
  box27686_24_gram1173_run0_eq

private def box27686_24_gram1173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1173_run0 0 0 1 10 (49315370295797) false).map Grid.toRows)
private def box27686_24_gram1173_left : Option (Grid 12) := box27686_24_gram1173_leftRows.map Grid.ofRows
private theorem box27686_24_gram1173_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1173_run0 0 0 1 10 (49315370295797) false = box27686_24_gram1173_left := by decide +kernel

private def box27686_24_gram1173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1173_run0 0 0 1 10 (49315370295797) true).map Grid.toRows)
private def box27686_24_gram1173_right : Option (Grid 12) := box27686_24_gram1173_rightRows.map Grid.ofRows
private theorem box27686_24_gram1173_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1173_run0 0 0 1 10 (49315370295797) true = box27686_24_gram1173_right := by decide +kernel

private def box27686_24_gram1174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1173_left.bind (run row27686Orientation.signs 16 0xa8718741849098407184817487a1408184718490984084a78173807387a1a471))).map Grid.toRows)
private def box27686_24_gram1174_run0 : Option (Grid 12) := box27686_24_gram1174_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1174_run0_eq : (box27686_24_gram1173_left.bind (run row27686Orientation.signs 16 0xa8718741849098407184817487a1408184718490984084a78173807387a1a471)) = box27686_24_gram1174_run0 := by decide +kernel

private theorem box27686_24_gram1174_run : box27686_24_gram1173_left.bind (run row27686Orientation.signs 16 0xa8718741849098407184817487a1408184718490984084a78173807387a1a471) = box27686_24_gram1174_run0 :=
  box27686_24_gram1174_run0_eq

def box27686_24_gram1174 : Tree 12 := .close 16 0xa8718741849098407184817487a1408184718490984084a78173807387a1a471
private theorem box27686_24_gram1174_checked : box27686_24_gram1174.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1173_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1174_run (by decide +kernel)

private def box27686_24_gram1175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1173_right.bind (run row27686Orientation.signs 19 0x873171948193978391839173817387a1981091748193978391739810917497839830807387a1))).map Grid.toRows)
private def box27686_24_gram1175_run0 : Option (Grid 12) := box27686_24_gram1175_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1175_run0_eq : (box27686_24_gram1173_right.bind (run row27686Orientation.signs 19 0x873171948193978391839173817387a1981091748193978391739810917497839830807387a1)) = box27686_24_gram1175_run0 := by decide +kernel

private theorem box27686_24_gram1175_run : box27686_24_gram1173_right.bind (run row27686Orientation.signs 19 0x873171948193978391839173817387a1981091748193978391739810917497839830807387a1) = box27686_24_gram1175_run0 :=
  box27686_24_gram1175_run0_eq

def box27686_24_gram1175 : Tree 12 := .close 19 0x873171948193978391839173817387a1981091748193978391739810917497839830807387a1
private theorem box27686_24_gram1175_checked : box27686_24_gram1175.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1173_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1175_run (by decide +kernel)

def box27686_24_gram1173 : Tree 12 := .split 2 0x84717031 1 10 (49315370295797) box27686_24_gram1174 box27686_24_gram1175
theorem box27686_24_gram1173_checked : box27686_24_gram1173.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1172_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1173_run box27686_24_gram1173_left_eq box27686_24_gram1173_right_eq box27686_24_gram1174_checked box27686_24_gram1175_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
