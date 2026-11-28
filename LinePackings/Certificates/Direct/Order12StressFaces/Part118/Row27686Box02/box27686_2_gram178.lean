module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.Bounds

/-! # Gram checks for row 27686 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_2_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram177_left.bind (run row27686Orientation.signs 1 0x7032))).map Grid.toRows)
private def box27686_2_gram178_run0 : Option (Grid 12) := box27686_2_gram178_run0Rows.map Grid.ofRows
private theorem box27686_2_gram178_run0_eq : (box27686_2_gram177_left.bind (run row27686Orientation.signs 1 0x7032)) = box27686_2_gram178_run0 := by decide +kernel

private theorem box27686_2_gram178_run : box27686_2_gram177_left.bind (run row27686Orientation.signs 1 0x7032) = box27686_2_gram178_run0 :=
  box27686_2_gram178_run0_eq

private def box27686_2_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram178_run0 0 0 1 7 (-62096059921958) false).map Grid.toRows)
private def box27686_2_gram178_left : Option (Grid 12) := box27686_2_gram178_leftRows.map Grid.ofRows
private theorem box27686_2_gram178_left_eq : splitChild? row27686Orientation.signs box27686_2_gram178_run0 0 0 1 7 (-62096059921958) false = box27686_2_gram178_left := by decide +kernel

private def box27686_2_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram178_run0 0 0 1 7 (-62096059921958) true).map Grid.toRows)
private def box27686_2_gram178_right : Option (Grid 12) := box27686_2_gram178_rightRows.map Grid.ofRows
private theorem box27686_2_gram178_right_eq : splitChild? row27686Orientation.signs box27686_2_gram178_run0 0 0 1 7 (-62096059921958) true = box27686_2_gram178_right := by decide +kernel

private theorem box27686_2_gram179_run : box27686_2_gram178_left.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram178_left :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram178_left

private def box27686_2_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram178_left 0 0 1 10 (156926711306594) false).map Grid.toRows)
private def box27686_2_gram179_left : Option (Grid 12) := box27686_2_gram179_leftRows.map Grid.ofRows
private theorem box27686_2_gram179_left_eq : splitChild? row27686Orientation.signs box27686_2_gram178_left 0 0 1 10 (156926711306594) false = box27686_2_gram179_left := by decide +kernel

private def box27686_2_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram178_left 0 0 1 10 (156926711306594) true).map Grid.toRows)
private def box27686_2_gram179_right : Option (Grid 12) := box27686_2_gram179_rightRows.map Grid.ofRows
private theorem box27686_2_gram179_right_eq : splitChild? row27686Orientation.signs box27686_2_gram178_left 0 0 1 10 (156926711306594) true = box27686_2_gram179_right := by decide +kernel

private def box27686_2_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram179_left.bind (run row27686Orientation.signs 9 0x31744371437554717341437575a154a1a471))).map Grid.toRows)
private def box27686_2_gram180_run0 : Option (Grid 12) := box27686_2_gram180_run0Rows.map Grid.ofRows
private theorem box27686_2_gram180_run0_eq : (box27686_2_gram179_left.bind (run row27686Orientation.signs 9 0x31744371437554717341437575a154a1a471)) = box27686_2_gram180_run0 := by decide +kernel

private theorem box27686_2_gram180_run : box27686_2_gram179_left.bind (run row27686Orientation.signs 9 0x31744371437554717341437575a154a1a471) = box27686_2_gram180_run0 :=
  box27686_2_gram180_run0_eq

def box27686_2_gram180 : Tree 12 := .close 9 0x31744371437554717341437575a154a1a471
private theorem box27686_2_gram180_checked : box27686_2_gram180.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram179_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram180_run (by decide +kernel)

private def box27686_2_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram179_right.bind (run row27686Orientation.signs 6 0x7341437571a375a154a1a471))).map Grid.toRows)
private def box27686_2_gram181_run0 : Option (Grid 12) := box27686_2_gram181_run0Rows.map Grid.ofRows
private theorem box27686_2_gram181_run0_eq : (box27686_2_gram179_right.bind (run row27686Orientation.signs 6 0x7341437571a375a154a1a471)) = box27686_2_gram181_run0 := by decide +kernel

private theorem box27686_2_gram181_run : box27686_2_gram179_right.bind (run row27686Orientation.signs 6 0x7341437571a375a154a1a471) = box27686_2_gram181_run0 :=
  box27686_2_gram181_run0_eq

def box27686_2_gram181 : Tree 12 := .close 6 0x7341437571a375a154a1a471
private theorem box27686_2_gram181_checked : box27686_2_gram181.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram179_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram181_run (by decide +kernel)

def box27686_2_gram179 : Tree 12 := .split 0 0x0 1 10 (156926711306594) box27686_2_gram180 box27686_2_gram181
private theorem box27686_2_gram179_checked : box27686_2_gram179.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram178_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram179_run box27686_2_gram179_left_eq box27686_2_gram179_right_eq box27686_2_gram180_checked box27686_2_gram181_checked

private def box27686_2_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram178_right.bind (run row27686Orientation.signs 16 0x7321213032102173327021307320703270313270732070327031327073207031))).map Grid.toRows)
private def box27686_2_gram182_run0 : Option (Grid 12) := box27686_2_gram182_run0Rows.map Grid.ofRows
private theorem box27686_2_gram182_run0_eq : (box27686_2_gram178_right.bind (run row27686Orientation.signs 16 0x7321213032102173327021307320703270313270732070327031327073207031)) = box27686_2_gram182_run0 := by decide +kernel

private theorem box27686_2_gram182_run : box27686_2_gram178_right.bind (run row27686Orientation.signs 16 0x7321213032102173327021307320703270313270732070327031327073207031) = box27686_2_gram182_run0 :=
  box27686_2_gram182_run0_eq

def box27686_2_gram182 : Tree 12 := .close 16 0x7321213032102173327021307320703270313270732070327031327073207031
private theorem box27686_2_gram182_checked : box27686_2_gram182.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram178_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram182_run (by decide +kernel)

def box27686_2_gram178 : Tree 12 := .split 1 0x7032 1 7 (-62096059921958) box27686_2_gram179 box27686_2_gram182
theorem box27686_2_gram178_checked : box27686_2_gram178.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram177_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram178_run box27686_2_gram178_left_eq box27686_2_gram178_right_eq box27686_2_gram179_checked box27686_2_gram182_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
