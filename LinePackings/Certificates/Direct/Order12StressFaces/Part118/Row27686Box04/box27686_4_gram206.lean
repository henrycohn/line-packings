module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.Bounds

/-! # Gram checks for row 27686 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_4_gram206_run : box27686_4_gram205_left.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram205_left :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram205_left

private def box27686_4_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram205_left 0 0 1 7 (-62993015669376) false).map Grid.toRows)
private def box27686_4_gram206_left : Option (Grid 12) := box27686_4_gram206_leftRows.map Grid.ofRows
private theorem box27686_4_gram206_left_eq : splitChild? row27686Orientation.signs box27686_4_gram205_left 0 0 1 7 (-62993015669376) false = box27686_4_gram206_left := by decide +kernel

private def box27686_4_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram205_left 0 0 1 7 (-62993015669376) true).map Grid.toRows)
private def box27686_4_gram206_right : Option (Grid 12) := box27686_4_gram206_rightRows.map Grid.ofRows
private theorem box27686_4_gram206_right_eq : splitChild? row27686Orientation.signs box27686_4_gram205_left 0 0 1 7 (-62993015669376) true = box27686_4_gram206_right := by decide +kernel

private theorem box27686_4_gram207_run : box27686_4_gram206_left.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram206_left :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram206_left

private def box27686_4_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram206_left 0 0 1 10 (157471987160355) false).map Grid.toRows)
private def box27686_4_gram207_left : Option (Grid 12) := box27686_4_gram207_leftRows.map Grid.ofRows
private theorem box27686_4_gram207_left_eq : splitChild? row27686Orientation.signs box27686_4_gram206_left 0 0 1 10 (157471987160355) false = box27686_4_gram207_left := by decide +kernel

private def box27686_4_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram206_left 0 0 1 10 (157471987160355) true).map Grid.toRows)
private def box27686_4_gram207_right : Option (Grid 12) := box27686_4_gram207_rightRows.map Grid.ofRows
private theorem box27686_4_gram207_right_eq : splitChild? row27686Orientation.signs box27686_4_gram206_left 0 0 1 10 (157471987160355) true = box27686_4_gram207_right := by decide +kernel

private def box27686_4_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram207_left.bind (run row27686Orientation.signs 10 0x317471434371437554717341437575a154a1a471))).map Grid.toRows)
private def box27686_4_gram208_run0 : Option (Grid 12) := box27686_4_gram208_run0Rows.map Grid.ofRows
private theorem box27686_4_gram208_run0_eq : (box27686_4_gram207_left.bind (run row27686Orientation.signs 10 0x317471434371437554717341437575a154a1a471)) = box27686_4_gram208_run0 := by decide +kernel

private theorem box27686_4_gram208_run : box27686_4_gram207_left.bind (run row27686Orientation.signs 10 0x317471434371437554717341437575a154a1a471) = box27686_4_gram208_run0 :=
  box27686_4_gram208_run0_eq

def box27686_4_gram208 : Tree 12 := .close 10 0x317471434371437554717341437575a154a1a471
private theorem box27686_4_gram208_checked : box27686_4_gram208.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram207_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram208_run (by decide +kernel)

private def box27686_4_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram207_right.bind (run row27686Orientation.signs 6 0x7341437571a375a154a1a471))).map Grid.toRows)
private def box27686_4_gram209_run0 : Option (Grid 12) := box27686_4_gram209_run0Rows.map Grid.ofRows
private theorem box27686_4_gram209_run0_eq : (box27686_4_gram207_right.bind (run row27686Orientation.signs 6 0x7341437571a375a154a1a471)) = box27686_4_gram209_run0 := by decide +kernel

private theorem box27686_4_gram209_run : box27686_4_gram207_right.bind (run row27686Orientation.signs 6 0x7341437571a375a154a1a471) = box27686_4_gram209_run0 :=
  box27686_4_gram209_run0_eq

def box27686_4_gram209 : Tree 12 := .close 6 0x7341437571a375a154a1a471
private theorem box27686_4_gram209_checked : box27686_4_gram209.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram207_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram209_run (by decide +kernel)

def box27686_4_gram207 : Tree 12 := .split 0 0x0 1 10 (157471987160355) box27686_4_gram208 box27686_4_gram209
private theorem box27686_4_gram207_checked : box27686_4_gram207.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram206_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram207_run box27686_4_gram207_left_eq box27686_4_gram207_right_eq box27686_4_gram208_checked box27686_4_gram209_checked

private def box27686_4_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram206_right.bind (run row27686Orientation.signs 18 0x732121303210217332702130732070327031327073207031732071a3a371703173207031))).map Grid.toRows)
private def box27686_4_gram210_run0 : Option (Grid 12) := box27686_4_gram210_run0Rows.map Grid.ofRows
private theorem box27686_4_gram210_run0_eq : (box27686_4_gram206_right.bind (run row27686Orientation.signs 18 0x732121303210217332702130732070327031327073207031732071a3a371703173207031)) = box27686_4_gram210_run0 := by decide +kernel

private theorem box27686_4_gram210_run : box27686_4_gram206_right.bind (run row27686Orientation.signs 18 0x732121303210217332702130732070327031327073207031732071a3a371703173207031) = box27686_4_gram210_run0 :=
  box27686_4_gram210_run0_eq

def box27686_4_gram210 : Tree 12 := .close 18 0x732121303210217332702130732070327031327073207031732071a3a371703173207031
private theorem box27686_4_gram210_checked : box27686_4_gram210.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram206_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram210_run (by decide +kernel)

def box27686_4_gram206 : Tree 12 := .split 0 0x0 1 7 (-62993015669376) box27686_4_gram207 box27686_4_gram210
theorem box27686_4_gram206_checked : box27686_4_gram206.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram205_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram206_run box27686_4_gram206_left_eq box27686_4_gram206_right_eq box27686_4_gram207_checked box27686_4_gram210_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
