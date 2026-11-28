module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box15.Bounds

/-! # Gram checks for row 12184 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12184_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram25_left.bind (run row12184Orientation.signs 8 0x72302130321021303210327021707230))).map Grid.toRows)
private def box12184_15_gram26_run0 : Option (Grid 12) := box12184_15_gram26_run0Rows.map Grid.ofRows
private theorem box12184_15_gram26_run0_eq : (box12184_15_gram25_left.bind (run row12184Orientation.signs 8 0x72302130321021303210327021707230)) = box12184_15_gram26_run0 := by decide +kernel

private theorem box12184_15_gram26_run : box12184_15_gram25_left.bind (run row12184Orientation.signs 8 0x72302130321021303210327021707230) = box12184_15_gram26_run0 :=
  box12184_15_gram26_run0_eq

private def box12184_15_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram26_run0 0 0 0 5 (187221046937459) false).map Grid.toRows)
private def box12184_15_gram26_left : Option (Grid 12) := box12184_15_gram26_leftRows.map Grid.ofRows
private theorem box12184_15_gram26_left_eq : splitChild? row12184Orientation.signs box12184_15_gram26_run0 0 0 0 5 (187221046937459) false = box12184_15_gram26_left := by decide +kernel

private def box12184_15_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram26_run0 0 0 0 5 (187221046937459) true).map Grid.toRows)
private def box12184_15_gram26_right : Option (Grid 12) := box12184_15_gram26_rightRows.map Grid.ofRows
private theorem box12184_15_gram26_right_eq : splitChild? row12184Orientation.signs box12184_15_gram26_run0 0 0 0 5 (187221046937459) true = box12184_15_gram26_right := by decide +kernel

private def box12184_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram26_left.bind (run row12184Orientation.signs 4 0x7052725151705120))).map Grid.toRows)
private def box12184_15_gram27_run0 : Option (Grid 12) := box12184_15_gram27_run0Rows.map Grid.ofRows
private theorem box12184_15_gram27_run0_eq : (box12184_15_gram26_left.bind (run row12184Orientation.signs 4 0x7052725151705120)) = box12184_15_gram27_run0 := by decide +kernel

private theorem box12184_15_gram27_run : box12184_15_gram26_left.bind (run row12184Orientation.signs 4 0x7052725151705120) = box12184_15_gram27_run0 :=
  box12184_15_gram27_run0_eq

def box12184_15_gram27 : Tree 12 := .close 4 0x7052725151705120
private theorem box12184_15_gram27_checked : box12184_15_gram27.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram26_left = true :=
  Tree.checkToFrom_close_eq box12184_15_gram27_run (by decide +kernel)

private def box12184_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram26_right.bind (run row12184Orientation.signs 9 0x207570527230321021303210213032707250))).map Grid.toRows)
private def box12184_15_gram28_run0 : Option (Grid 12) := box12184_15_gram28_run0Rows.map Grid.ofRows
private theorem box12184_15_gram28_run0_eq : (box12184_15_gram26_right.bind (run row12184Orientation.signs 9 0x207570527230321021303210213032707250)) = box12184_15_gram28_run0 := by decide +kernel

private theorem box12184_15_gram28_run : box12184_15_gram26_right.bind (run row12184Orientation.signs 9 0x207570527230321021303210213032707250) = box12184_15_gram28_run0 :=
  box12184_15_gram28_run0_eq

def box12184_15_gram28 : Tree 12 := .close 9 0x207570527230321021303210213032707250
private theorem box12184_15_gram28_checked : box12184_15_gram28.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram26_right = true :=
  Tree.checkToFrom_close_eq box12184_15_gram28_run (by decide +kernel)

def box12184_15_gram26 : Tree 12 := .split 8 0x72302130321021303210327021707230 0 5 (187221046937459) box12184_15_gram27 box12184_15_gram28
theorem box12184_15_gram26_checked : box12184_15_gram26.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram25_left = true :=
  Tree.checkToFrom_split_eq box12184_15_gram26_run box12184_15_gram26_left_eq box12184_15_gram26_right_eq box12184_15_gram27_checked box12184_15_gram28_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
