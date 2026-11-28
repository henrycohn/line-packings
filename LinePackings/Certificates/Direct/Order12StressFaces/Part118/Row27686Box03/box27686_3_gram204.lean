module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.Bounds

/-! # Gram checks for row 27686 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_3_gram204_run : box27686_3_gram203_left.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram203_left :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram203_left

private def box27686_3_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram203_left 0 0 1 7 (-62544355963931) false).map Grid.toRows)
private def box27686_3_gram204_left : Option (Grid 12) := box27686_3_gram204_leftRows.map Grid.ofRows
private theorem box27686_3_gram204_left_eq : splitChild? row27686Orientation.signs box27686_3_gram203_left 0 0 1 7 (-62544355963931) false = box27686_3_gram204_left := by decide +kernel

private def box27686_3_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram203_left 0 0 1 7 (-62544355963931) true).map Grid.toRows)
private def box27686_3_gram204_right : Option (Grid 12) := box27686_3_gram204_rightRows.map Grid.ofRows
private theorem box27686_3_gram204_right_eq : splitChild? row27686Orientation.signs box27686_3_gram203_left 0 0 1 7 (-62544355963931) true = box27686_3_gram204_right := by decide +kernel

private theorem box27686_3_gram205_run : box27686_3_gram204_left.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram204_left :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram204_left

private def box27686_3_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram204_left 0 0 1 10 (157199288622896) false).map Grid.toRows)
private def box27686_3_gram205_left : Option (Grid 12) := box27686_3_gram205_leftRows.map Grid.ofRows
private theorem box27686_3_gram205_left_eq : splitChild? row27686Orientation.signs box27686_3_gram204_left 0 0 1 10 (157199288622896) false = box27686_3_gram205_left := by decide +kernel

private def box27686_3_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram204_left 0 0 1 10 (157199288622896) true).map Grid.toRows)
private def box27686_3_gram205_right : Option (Grid 12) := box27686_3_gram205_rightRows.map Grid.ofRows
private theorem box27686_3_gram205_right_eq : splitChild? row27686Orientation.signs box27686_3_gram204_left 0 0 1 10 (157199288622896) true = box27686_3_gram205_right := by decide +kernel

private def box27686_3_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram205_left.bind (run row27686Orientation.signs 10 0x317471434371437554717341437575a154a1a471))).map Grid.toRows)
private def box27686_3_gram206_run0 : Option (Grid 12) := box27686_3_gram206_run0Rows.map Grid.ofRows
private theorem box27686_3_gram206_run0_eq : (box27686_3_gram205_left.bind (run row27686Orientation.signs 10 0x317471434371437554717341437575a154a1a471)) = box27686_3_gram206_run0 := by decide +kernel

private theorem box27686_3_gram206_run : box27686_3_gram205_left.bind (run row27686Orientation.signs 10 0x317471434371437554717341437575a154a1a471) = box27686_3_gram206_run0 :=
  box27686_3_gram206_run0_eq

def box27686_3_gram206 : Tree 12 := .close 10 0x317471434371437554717341437575a154a1a471
private theorem box27686_3_gram206_checked : box27686_3_gram206.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram205_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram206_run (by decide +kernel)

private def box27686_3_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram205_right.bind (run row27686Orientation.signs 6 0x7341437571a375a154a1a471))).map Grid.toRows)
private def box27686_3_gram207_run0 : Option (Grid 12) := box27686_3_gram207_run0Rows.map Grid.ofRows
private theorem box27686_3_gram207_run0_eq : (box27686_3_gram205_right.bind (run row27686Orientation.signs 6 0x7341437571a375a154a1a471)) = box27686_3_gram207_run0 := by decide +kernel

private theorem box27686_3_gram207_run : box27686_3_gram205_right.bind (run row27686Orientation.signs 6 0x7341437571a375a154a1a471) = box27686_3_gram207_run0 :=
  box27686_3_gram207_run0_eq

def box27686_3_gram207 : Tree 12 := .close 6 0x7341437571a375a154a1a471
private theorem box27686_3_gram207_checked : box27686_3_gram207.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram205_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram207_run (by decide +kernel)

def box27686_3_gram205 : Tree 12 := .split 0 0x0 1 10 (157199288622896) box27686_3_gram206 box27686_3_gram207
private theorem box27686_3_gram205_checked : box27686_3_gram205.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram204_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram205_run box27686_3_gram205_left_eq box27686_3_gram205_right_eq box27686_3_gram206_checked box27686_3_gram207_checked

private def box27686_3_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram204_right.bind (run row27686Orientation.signs 25 0x702121702130712032102173703270313270213073207032703132707320703270313270732070327031732071a3a3717031))).map Grid.toRows)
private def box27686_3_gram208_run0 : Option (Grid 12) := box27686_3_gram208_run0Rows.map Grid.ofRows
private theorem box27686_3_gram208_run0_eq : (box27686_3_gram204_right.bind (run row27686Orientation.signs 25 0x702121702130712032102173703270313270213073207032703132707320703270313270732070327031732071a3a3717031)) = box27686_3_gram208_run0 := by decide +kernel

private theorem box27686_3_gram208_run : box27686_3_gram204_right.bind (run row27686Orientation.signs 25 0x702121702130712032102173703270313270213073207032703132707320703270313270732070327031732071a3a3717031) = box27686_3_gram208_run0 :=
  box27686_3_gram208_run0_eq

def box27686_3_gram208 : Tree 12 := .close 25 0x702121702130712032102173703270313270213073207032703132707320703270313270732070327031732071a3a3717031
private theorem box27686_3_gram208_checked : box27686_3_gram208.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram204_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram208_run (by decide +kernel)

def box27686_3_gram204 : Tree 12 := .split 0 0x0 1 7 (-62544355963931) box27686_3_gram205 box27686_3_gram208
theorem box27686_3_gram204_checked : box27686_3_gram204.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram203_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram204_run box27686_3_gram204_left_eq box27686_3_gram204_right_eq box27686_3_gram205_checked box27686_3_gram208_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
