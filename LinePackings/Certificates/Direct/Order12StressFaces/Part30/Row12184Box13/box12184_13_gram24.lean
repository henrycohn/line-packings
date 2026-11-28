module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box13.Bounds

/-! # Gram checks for row 12184 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12184_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram23_left.bind (run row12184Orientation.signs 4 0x7230321021303270))).map Grid.toRows)
private def box12184_13_gram24_run0 : Option (Grid 12) := box12184_13_gram24_run0Rows.map Grid.ofRows
private theorem box12184_13_gram24_run0_eq : (box12184_13_gram23_left.bind (run row12184Orientation.signs 4 0x7230321021303270)) = box12184_13_gram24_run0 := by decide +kernel

private theorem box12184_13_gram24_run : box12184_13_gram23_left.bind (run row12184Orientation.signs 4 0x7230321021303270) = box12184_13_gram24_run0 :=
  box12184_13_gram24_run0_eq

private def box12184_13_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_13_gram24_run0 0 0 0 7 (53843290103756) false).map Grid.toRows)
private def box12184_13_gram24_left : Option (Grid 12) := box12184_13_gram24_leftRows.map Grid.ofRows
private theorem box12184_13_gram24_left_eq : splitChild? row12184Orientation.signs box12184_13_gram24_run0 0 0 0 7 (53843290103756) false = box12184_13_gram24_left := by decide +kernel

private def box12184_13_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_13_gram24_run0 0 0 0 7 (53843290103756) true).map Grid.toRows)
private def box12184_13_gram24_right : Option (Grid 12) := box12184_13_gram24_rightRows.map Grid.ofRows
private theorem box12184_13_gram24_right_eq : splitChild? row12184Orientation.signs box12184_13_gram24_run0 0 0 0 7 (53843290103756) true = box12184_13_gram24_right := by decide +kernel

private def box12184_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram24_left.bind (run row12184Orientation.signs 2 0x70527230))).map Grid.toRows)
private def box12184_13_gram25_run0 : Option (Grid 12) := box12184_13_gram25_run0Rows.map Grid.ofRows
private theorem box12184_13_gram25_run0_eq : (box12184_13_gram24_left.bind (run row12184Orientation.signs 2 0x70527230)) = box12184_13_gram25_run0 := by decide +kernel

private theorem box12184_13_gram25_run : box12184_13_gram24_left.bind (run row12184Orientation.signs 2 0x70527230) = box12184_13_gram25_run0 :=
  box12184_13_gram25_run0_eq

def box12184_13_gram25 : Tree 12 := .close 2 0x70527230
private theorem box12184_13_gram25_checked : box12184_13_gram25.checkToFrom row12184Orientation.signs (fun _ => false) box12184_13_gram24_left = true :=
  Tree.checkToFrom_close_eq box12184_13_gram25_run (by decide +kernel)

private def box12184_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram24_right.bind (run row12184Orientation.signs 8 0x70527251517072305120321021707130))).map Grid.toRows)
private def box12184_13_gram26_run0 : Option (Grid 12) := box12184_13_gram26_run0Rows.map Grid.ofRows
private theorem box12184_13_gram26_run0_eq : (box12184_13_gram24_right.bind (run row12184Orientation.signs 8 0x70527251517072305120321021707130)) = box12184_13_gram26_run0 := by decide +kernel

private theorem box12184_13_gram26_run : box12184_13_gram24_right.bind (run row12184Orientation.signs 8 0x70527251517072305120321021707130) = box12184_13_gram26_run0 :=
  box12184_13_gram26_run0_eq

def box12184_13_gram26 : Tree 12 := .close 8 0x70527251517072305120321021707130
private theorem box12184_13_gram26_checked : box12184_13_gram26.checkToFrom row12184Orientation.signs (fun _ => false) box12184_13_gram24_right = true :=
  Tree.checkToFrom_close_eq box12184_13_gram26_run (by decide +kernel)

def box12184_13_gram24 : Tree 12 := .split 4 0x7230321021303270 0 7 (53843290103756) box12184_13_gram25 box12184_13_gram26
theorem box12184_13_gram24_checked : box12184_13_gram24.checkToFrom row12184Orientation.signs (fun _ => false) box12184_13_gram23_left = true :=
  Tree.checkToFrom_split_eq box12184_13_gram24_run box12184_13_gram24_left_eq box12184_13_gram24_right_eq box12184_13_gram25_checked box12184_13_gram26_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
