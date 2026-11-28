module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.Bounds

/-! # Gram checks for row 27686 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_5_gram208_run : box27686_5_gram207_left.bind (run row27686Orientation.signs 0 0x0) = box27686_5_gram207_left :=
  run_from_zero row27686Orientation.signs 0 box27686_5_gram207_left

private def box27686_5_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram207_left 0 0 1 10 (157744806918971) false).map Grid.toRows)
private def box27686_5_gram208_left : Option (Grid 12) := box27686_5_gram208_leftRows.map Grid.ofRows
private theorem box27686_5_gram208_left_eq : splitChild? row27686Orientation.signs box27686_5_gram207_left 0 0 1 10 (157744806918971) false = box27686_5_gram208_left := by decide +kernel

private def box27686_5_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram207_left 0 0 1 10 (157744806918971) true).map Grid.toRows)
private def box27686_5_gram208_right : Option (Grid 12) := box27686_5_gram208_rightRows.map Grid.ofRows
private theorem box27686_5_gram208_right_eq : splitChild? row27686Orientation.signs box27686_5_gram207_left 0 0 1 10 (157744806918971) true = box27686_5_gram208_right := by decide +kernel

private theorem box27686_5_gram209_run : box27686_5_gram208_left.bind (run row27686Orientation.signs 0 0x0) = box27686_5_gram208_left :=
  run_from_zero row27686Orientation.signs 0 box27686_5_gram208_left

private def box27686_5_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram208_left 0 0 1 7 (-63514890297673) false).map Grid.toRows)
private def box27686_5_gram209_left : Option (Grid 12) := box27686_5_gram209_leftRows.map Grid.ofRows
private theorem box27686_5_gram209_left_eq : splitChild? row27686Orientation.signs box27686_5_gram208_left 0 0 1 7 (-63514890297673) false = box27686_5_gram209_left := by decide +kernel

private def box27686_5_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram208_left 0 0 1 7 (-63514890297673) true).map Grid.toRows)
private def box27686_5_gram209_right : Option (Grid 12) := box27686_5_gram209_rightRows.map Grid.ofRows
private theorem box27686_5_gram209_right_eq : splitChild? row27686Orientation.signs box27686_5_gram208_left 0 0 1 7 (-63514890297673) true = box27686_5_gram209_right := by decide +kernel

private def box27686_5_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram209_left.bind (run row27686Orientation.signs 10 0x317471434371437554717341437575a154a1a471))).map Grid.toRows)
private def box27686_5_gram210_run0 : Option (Grid 12) := box27686_5_gram210_run0Rows.map Grid.ofRows
private theorem box27686_5_gram210_run0_eq : (box27686_5_gram209_left.bind (run row27686Orientation.signs 10 0x317471434371437554717341437575a154a1a471)) = box27686_5_gram210_run0 := by decide +kernel

private theorem box27686_5_gram210_run : box27686_5_gram209_left.bind (run row27686Orientation.signs 10 0x317471434371437554717341437575a154a1a471) = box27686_5_gram210_run0 :=
  box27686_5_gram210_run0_eq

def box27686_5_gram210 : Tree 12 := .close 10 0x317471434371437554717341437575a154a1a471
private theorem box27686_5_gram210_checked : box27686_5_gram210.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram209_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram210_run (by decide +kernel)

private def box27686_5_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram209_right.bind (run row27686Orientation.signs 19 0x732121303210217332702130732070327031327073207032703173207031732071a3a3717031))).map Grid.toRows)
private def box27686_5_gram211_run0 : Option (Grid 12) := box27686_5_gram211_run0Rows.map Grid.ofRows
private theorem box27686_5_gram211_run0_eq : (box27686_5_gram209_right.bind (run row27686Orientation.signs 19 0x732121303210217332702130732070327031327073207032703173207031732071a3a3717031)) = box27686_5_gram211_run0 := by decide +kernel

private theorem box27686_5_gram211_run : box27686_5_gram209_right.bind (run row27686Orientation.signs 19 0x732121303210217332702130732070327031327073207032703173207031732071a3a3717031) = box27686_5_gram211_run0 :=
  box27686_5_gram211_run0_eq

def box27686_5_gram211 : Tree 12 := .close 19 0x732121303210217332702130732070327031327073207032703173207031732071a3a3717031
private theorem box27686_5_gram211_checked : box27686_5_gram211.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram209_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram211_run (by decide +kernel)

def box27686_5_gram209 : Tree 12 := .split 0 0x0 1 7 (-63514890297673) box27686_5_gram210 box27686_5_gram211
private theorem box27686_5_gram209_checked : box27686_5_gram209.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram208_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram209_run box27686_5_gram209_left_eq box27686_5_gram209_right_eq box27686_5_gram210_checked box27686_5_gram211_checked

private def box27686_5_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram208_right.bind (run row27686Orientation.signs 7 0x7341437575a371a354a1a471a371))).map Grid.toRows)
private def box27686_5_gram212_run0 : Option (Grid 12) := box27686_5_gram212_run0Rows.map Grid.ofRows
private theorem box27686_5_gram212_run0_eq : (box27686_5_gram208_right.bind (run row27686Orientation.signs 7 0x7341437575a371a354a1a471a371)) = box27686_5_gram212_run0 := by decide +kernel

private theorem box27686_5_gram212_run : box27686_5_gram208_right.bind (run row27686Orientation.signs 7 0x7341437575a371a354a1a471a371) = box27686_5_gram212_run0 :=
  box27686_5_gram212_run0_eq

def box27686_5_gram212 : Tree 12 := .close 7 0x7341437575a371a354a1a471a371
private theorem box27686_5_gram212_checked : box27686_5_gram212.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram208_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram212_run (by decide +kernel)

def box27686_5_gram208 : Tree 12 := .split 0 0x0 1 10 (157744806918971) box27686_5_gram209 box27686_5_gram212
theorem box27686_5_gram208_checked : box27686_5_gram208.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram207_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram208_run box27686_5_gram208_left_eq box27686_5_gram208_right_eq box27686_5_gram209_checked box27686_5_gram212_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
