module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box14.Bounds

/-! # Gram checks for row 12184 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12184_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram23_left.bind (run row12184Orientation.signs 7 0x7230213032102130321032702170))).map Grid.toRows)
private def box12184_14_gram24_run0 : Option (Grid 12) := box12184_14_gram24_run0Rows.map Grid.ofRows
private theorem box12184_14_gram24_run0_eq : (box12184_14_gram23_left.bind (run row12184Orientation.signs 7 0x7230213032102130321032702170)) = box12184_14_gram24_run0 := by decide +kernel

private theorem box12184_14_gram24_run : box12184_14_gram23_left.bind (run row12184Orientation.signs 7 0x7230213032102130321032702170) = box12184_14_gram24_run0 :=
  box12184_14_gram24_run0_eq

private def box12184_14_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_14_gram24_run0 0 0 0 5 (186760539307031) false).map Grid.toRows)
private def box12184_14_gram24_left : Option (Grid 12) := box12184_14_gram24_leftRows.map Grid.ofRows
private theorem box12184_14_gram24_left_eq : splitChild? row12184Orientation.signs box12184_14_gram24_run0 0 0 0 5 (186760539307031) false = box12184_14_gram24_left := by decide +kernel

private def box12184_14_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_14_gram24_run0 0 0 0 5 (186760539307031) true).map Grid.toRows)
private def box12184_14_gram24_right : Option (Grid 12) := box12184_14_gram24_rightRows.map Grid.ofRows
private theorem box12184_14_gram24_right_eq : splitChild? row12184Orientation.signs box12184_14_gram24_run0 0 0 0 5 (186760539307031) true = box12184_14_gram24_right := by decide +kernel

private def box12184_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram24_left.bind (run row12184Orientation.signs 4 0x7052725151705120))).map Grid.toRows)
private def box12184_14_gram25_run0 : Option (Grid 12) := box12184_14_gram25_run0Rows.map Grid.ofRows
private theorem box12184_14_gram25_run0_eq : (box12184_14_gram24_left.bind (run row12184Orientation.signs 4 0x7052725151705120)) = box12184_14_gram25_run0 := by decide +kernel

private theorem box12184_14_gram25_run : box12184_14_gram24_left.bind (run row12184Orientation.signs 4 0x7052725151705120) = box12184_14_gram25_run0 :=
  box12184_14_gram25_run0_eq

def box12184_14_gram25 : Tree 12 := .close 4 0x7052725151705120
private theorem box12184_14_gram25_checked : box12184_14_gram25.checkToFrom row12184Orientation.signs (fun _ => false) box12184_14_gram24_left = true :=
  Tree.checkToFrom_close_eq box12184_14_gram25_run (by decide +kernel)

private def box12184_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram24_right.bind (run row12184Orientation.signs 7 0x2075705272303210213032707250))).map Grid.toRows)
private def box12184_14_gram26_run0 : Option (Grid 12) := box12184_14_gram26_run0Rows.map Grid.ofRows
private theorem box12184_14_gram26_run0_eq : (box12184_14_gram24_right.bind (run row12184Orientation.signs 7 0x2075705272303210213032707250)) = box12184_14_gram26_run0 := by decide +kernel

private theorem box12184_14_gram26_run : box12184_14_gram24_right.bind (run row12184Orientation.signs 7 0x2075705272303210213032707250) = box12184_14_gram26_run0 :=
  box12184_14_gram26_run0_eq

def box12184_14_gram26 : Tree 12 := .close 7 0x2075705272303210213032707250
private theorem box12184_14_gram26_checked : box12184_14_gram26.checkToFrom row12184Orientation.signs (fun _ => false) box12184_14_gram24_right = true :=
  Tree.checkToFrom_close_eq box12184_14_gram26_run (by decide +kernel)

def box12184_14_gram24 : Tree 12 := .split 7 0x7230213032102130321032702170 0 5 (186760539307031) box12184_14_gram25 box12184_14_gram26
theorem box12184_14_gram24_checked : box12184_14_gram24.checkToFrom row12184Orientation.signs (fun _ => false) box12184_14_gram23_left = true :=
  Tree.checkToFrom_split_eq box12184_14_gram24_run box12184_14_gram24_left_eq box12184_14_gram24_right_eq box12184_14_gram25_checked box12184_14_gram26_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
