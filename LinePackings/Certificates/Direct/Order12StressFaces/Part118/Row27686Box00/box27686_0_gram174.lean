module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box00.Bounds

/-! # Gram checks for row 27686 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_0_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram173_left.bind (run row27686Orientation.signs 2 0x703275a3))).map Grid.toRows)
private def box27686_0_gram174_run0 : Option (Grid 12) := box27686_0_gram174_run0Rows.map Grid.ofRows
private theorem box27686_0_gram174_run0_eq : (box27686_0_gram173_left.bind (run row27686Orientation.signs 2 0x703275a3)) = box27686_0_gram174_run0 := by decide +kernel

private theorem box27686_0_gram174_run : box27686_0_gram173_left.bind (run row27686Orientation.signs 2 0x703275a3) = box27686_0_gram174_run0 :=
  box27686_0_gram174_run0_eq

private def box27686_0_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram174_run0 0 0 1 7 (-61200558828428) false).map Grid.toRows)
private def box27686_0_gram174_left : Option (Grid 12) := box27686_0_gram174_leftRows.map Grid.ofRows
private theorem box27686_0_gram174_left_eq : splitChild? row27686Orientation.signs box27686_0_gram174_run0 0 0 1 7 (-61200558828428) false = box27686_0_gram174_left := by decide +kernel

private def box27686_0_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram174_run0 0 0 1 7 (-61200558828428) true).map Grid.toRows)
private def box27686_0_gram174_right : Option (Grid 12) := box27686_0_gram174_rightRows.map Grid.ofRows
private theorem box27686_0_gram174_right_eq : splitChild? row27686Orientation.signs box27686_0_gram174_run0 0 0 1 7 (-61200558828428) true = box27686_0_gram174_right := by decide +kernel

private theorem box27686_0_gram175_run : box27686_0_gram174_left.bind (run row27686Orientation.signs 0 0x0) = box27686_0_gram174_left :=
  run_from_zero row27686Orientation.signs 0 box27686_0_gram174_left

private def box27686_0_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram174_left 0 0 1 10 (156381920337462) false).map Grid.toRows)
private def box27686_0_gram175_left : Option (Grid 12) := box27686_0_gram175_leftRows.map Grid.ofRows
private theorem box27686_0_gram175_left_eq : splitChild? row27686Orientation.signs box27686_0_gram174_left 0 0 1 10 (156381920337462) false = box27686_0_gram175_left := by decide +kernel

private def box27686_0_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram174_left 0 0 1 10 (156381920337462) true).map Grid.toRows)
private def box27686_0_gram175_right : Option (Grid 12) := box27686_0_gram175_rightRows.map Grid.ofRows
private theorem box27686_0_gram175_right_eq : splitChild? row27686Orientation.signs box27686_0_gram174_left 0 0 1 10 (156381920337462) true = box27686_0_gram175_right := by decide +kernel

private def box27686_0_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram175_left.bind (run row27686Orientation.signs 7 0x317443717341437575a154a1a471))).map Grid.toRows)
private def box27686_0_gram176_run0 : Option (Grid 12) := box27686_0_gram176_run0Rows.map Grid.ofRows
private theorem box27686_0_gram176_run0_eq : (box27686_0_gram175_left.bind (run row27686Orientation.signs 7 0x317443717341437575a154a1a471)) = box27686_0_gram176_run0 := by decide +kernel

private theorem box27686_0_gram176_run : box27686_0_gram175_left.bind (run row27686Orientation.signs 7 0x317443717341437575a154a1a471) = box27686_0_gram176_run0 :=
  box27686_0_gram176_run0_eq

def box27686_0_gram176 : Tree 12 := .close 7 0x317443717341437575a154a1a471
private theorem box27686_0_gram176_checked : box27686_0_gram176.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram175_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram176_run (by decide +kernel)

private def box27686_0_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram175_right.bind (run row27686Orientation.signs 6 0x7341437571a375a154a1a471))).map Grid.toRows)
private def box27686_0_gram177_run0 : Option (Grid 12) := box27686_0_gram177_run0Rows.map Grid.ofRows
private theorem box27686_0_gram177_run0_eq : (box27686_0_gram175_right.bind (run row27686Orientation.signs 6 0x7341437571a375a154a1a471)) = box27686_0_gram177_run0 := by decide +kernel

private theorem box27686_0_gram177_run : box27686_0_gram175_right.bind (run row27686Orientation.signs 6 0x7341437571a375a154a1a471) = box27686_0_gram177_run0 :=
  box27686_0_gram177_run0_eq

def box27686_0_gram177 : Tree 12 := .close 6 0x7341437571a375a154a1a471
private theorem box27686_0_gram177_checked : box27686_0_gram177.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram175_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram177_run (by decide +kernel)

def box27686_0_gram175 : Tree 12 := .split 0 0x0 1 10 (156381920337462) box27686_0_gram176 box27686_0_gram177
private theorem box27686_0_gram175_checked : box27686_0_gram175.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram174_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram175_run box27686_0_gram175_left_eq box27686_0_gram175_right_eq box27686_0_gram176_checked box27686_0_gram177_checked

private def box27686_0_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram174_right.bind (run row27686Orientation.signs 18 0x217021303210217370327031327021307320703270313270732070327031327073207031))).map Grid.toRows)
private def box27686_0_gram178_run0 : Option (Grid 12) := box27686_0_gram178_run0Rows.map Grid.ofRows
private theorem box27686_0_gram178_run0_eq : (box27686_0_gram174_right.bind (run row27686Orientation.signs 18 0x217021303210217370327031327021307320703270313270732070327031327073207031)) = box27686_0_gram178_run0 := by decide +kernel

private theorem box27686_0_gram178_run : box27686_0_gram174_right.bind (run row27686Orientation.signs 18 0x217021303210217370327031327021307320703270313270732070327031327073207031) = box27686_0_gram178_run0 :=
  box27686_0_gram178_run0_eq

def box27686_0_gram178 : Tree 12 := .close 18 0x217021303210217370327031327021307320703270313270732070327031327073207031
private theorem box27686_0_gram178_checked : box27686_0_gram178.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram174_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram178_run (by decide +kernel)

def box27686_0_gram174 : Tree 12 := .split 2 0x703275a3 1 7 (-61200558828428) box27686_0_gram175 box27686_0_gram178
theorem box27686_0_gram174_checked : box27686_0_gram174.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram173_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram174_run box27686_0_gram174_left_eq box27686_0_gram174_right_eq box27686_0_gram175_checked box27686_0_gram178_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
