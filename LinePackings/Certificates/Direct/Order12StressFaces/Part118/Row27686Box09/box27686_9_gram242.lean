module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box09.Bounds

/-! # Gram checks for row 27686 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_9_gram242_run : box27686_9_gram241_left.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram241_left :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram241_left

private def box27686_9_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram241_left 0 0 1 10 (158407875732333) false).map Grid.toRows)
private def box27686_9_gram242_left : Option (Grid 12) := box27686_9_gram242_leftRows.map Grid.ofRows
private theorem box27686_9_gram242_left_eq : splitChild? row27686Orientation.signs box27686_9_gram241_left 0 0 1 10 (158407875732333) false = box27686_9_gram242_left := by decide +kernel

private def box27686_9_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram241_left 0 0 1 10 (158407875732333) true).map Grid.toRows)
private def box27686_9_gram242_right : Option (Grid 12) := box27686_9_gram242_rightRows.map Grid.ofRows
private theorem box27686_9_gram242_right_eq : splitChild? row27686Orientation.signs box27686_9_gram241_left 0 0 1 10 (158407875732333) true = box27686_9_gram242_right := by decide +kernel

private theorem box27686_9_gram243_run : box27686_9_gram242_left.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram242_left :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram242_left

private def box27686_9_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram242_left 0 0 1 7 (-66899511131525) false).map Grid.toRows)
private def box27686_9_gram243_left : Option (Grid 12) := box27686_9_gram243_leftRows.map Grid.ofRows
private theorem box27686_9_gram243_left_eq : splitChild? row27686Orientation.signs box27686_9_gram242_left 0 0 1 7 (-66899511131525) false = box27686_9_gram243_left := by decide +kernel

private def box27686_9_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram242_left 0 0 1 7 (-66899511131525) true).map Grid.toRows)
private def box27686_9_gram243_right : Option (Grid 12) := box27686_9_gram243_rightRows.map Grid.ofRows
private theorem box27686_9_gram243_right_eq : splitChild? row27686Orientation.signs box27686_9_gram242_left 0 0 1 7 (-66899511131525) true = box27686_9_gram243_right := by decide +kernel

private def box27686_9_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram243_left.bind (run row27686Orientation.signs 11 0x3174437171434371437554717341437575a154a1a471))).map Grid.toRows)
private def box27686_9_gram244_run0 : Option (Grid 12) := box27686_9_gram244_run0Rows.map Grid.ofRows
private theorem box27686_9_gram244_run0_eq : (box27686_9_gram243_left.bind (run row27686Orientation.signs 11 0x3174437171434371437554717341437575a154a1a471)) = box27686_9_gram244_run0 := by decide +kernel

private theorem box27686_9_gram244_run : box27686_9_gram243_left.bind (run row27686Orientation.signs 11 0x3174437171434371437554717341437575a154a1a471) = box27686_9_gram244_run0 :=
  box27686_9_gram244_run0_eq

def box27686_9_gram244 : Tree 12 := .close 11 0x3174437171434371437554717341437575a154a1a471
private theorem box27686_9_gram244_checked : box27686_9_gram244.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram243_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram244_run (by decide +kernel)

private def box27686_9_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram243_right.bind (run row27686Orientation.signs 6 0x7032327070323270a4717031))).map Grid.toRows)
private def box27686_9_gram245_run0 : Option (Grid 12) := box27686_9_gram245_run0Rows.map Grid.ofRows
private theorem box27686_9_gram245_run0_eq : (box27686_9_gram243_right.bind (run row27686Orientation.signs 6 0x7032327070323270a4717031)) = box27686_9_gram245_run0 := by decide +kernel

private theorem box27686_9_gram245_run : box27686_9_gram243_right.bind (run row27686Orientation.signs 6 0x7032327070323270a4717031) = box27686_9_gram245_run0 :=
  box27686_9_gram245_run0_eq

private def box27686_9_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram245_run0 0 0 3 7 (-58304949809194) false).map Grid.toRows)
private def box27686_9_gram245_left : Option (Grid 12) := box27686_9_gram245_leftRows.map Grid.ofRows
private theorem box27686_9_gram245_left_eq : splitChild? row27686Orientation.signs box27686_9_gram245_run0 0 0 3 7 (-58304949809194) false = box27686_9_gram245_left := by decide +kernel

private def box27686_9_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram245_run0 0 0 3 7 (-58304949809194) true).map Grid.toRows)
private def box27686_9_gram245_right : Option (Grid 12) := box27686_9_gram245_rightRows.map Grid.ofRows
private theorem box27686_9_gram245_right_eq : splitChild? row27686Orientation.signs box27686_9_gram245_run0 0 0 3 7 (-58304949809194) true = box27686_9_gram245_right := by decide +kernel

private def box27686_9_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram245_left.bind (run row27686Orientation.signs 4 0x734143a771a3a371))).map Grid.toRows)
private def box27686_9_gram246_run0 : Option (Grid 12) := box27686_9_gram246_run0Rows.map Grid.ofRows
private theorem box27686_9_gram246_run0_eq : (box27686_9_gram245_left.bind (run row27686Orientation.signs 4 0x734143a771a3a371)) = box27686_9_gram246_run0 := by decide +kernel

private theorem box27686_9_gram246_run : box27686_9_gram245_left.bind (run row27686Orientation.signs 4 0x734143a771a3a371) = box27686_9_gram246_run0 :=
  box27686_9_gram246_run0_eq

def box27686_9_gram246 : Tree 12 := .close 4 0x734143a771a3a371
private theorem box27686_9_gram246_checked : box27686_9_gram246.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram245_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram246_run (by decide +kernel)

private def box27686_9_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram245_right.bind (run row27686Orientation.signs 10 0x7321217071302130321021737032703132702130))).map Grid.toRows)
private def box27686_9_gram247_run0 : Option (Grid 12) := box27686_9_gram247_run0Rows.map Grid.ofRows
private theorem box27686_9_gram247_run0_eq : (box27686_9_gram245_right.bind (run row27686Orientation.signs 10 0x7321217071302130321021737032703132702130)) = box27686_9_gram247_run0 := by decide +kernel

private theorem box27686_9_gram247_run : box27686_9_gram245_right.bind (run row27686Orientation.signs 10 0x7321217071302130321021737032703132702130) = box27686_9_gram247_run0 :=
  box27686_9_gram247_run0_eq

def box27686_9_gram247 : Tree 12 := .close 10 0x7321217071302130321021737032703132702130
private theorem box27686_9_gram247_checked : box27686_9_gram247.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram245_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram247_run (by decide +kernel)

def box27686_9_gram245 : Tree 12 := .split 6 0x7032327070323270a4717031 3 7 (-58304949809194) box27686_9_gram246 box27686_9_gram247
private theorem box27686_9_gram245_checked : box27686_9_gram245.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram243_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram245_run box27686_9_gram245_left_eq box27686_9_gram245_right_eq box27686_9_gram246_checked box27686_9_gram247_checked

def box27686_9_gram243 : Tree 12 := .split 0 0x0 1 7 (-66899511131525) box27686_9_gram244 box27686_9_gram245
private theorem box27686_9_gram243_checked : box27686_9_gram243.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram242_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram243_run box27686_9_gram243_left_eq box27686_9_gram243_right_eq box27686_9_gram244_checked box27686_9_gram245_checked

private def box27686_9_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram242_right.bind (run row27686Orientation.signs 7 0x7341437575a371a354a1a471a371))).map Grid.toRows)
private def box27686_9_gram248_run0 : Option (Grid 12) := box27686_9_gram248_run0Rows.map Grid.ofRows
private theorem box27686_9_gram248_run0_eq : (box27686_9_gram242_right.bind (run row27686Orientation.signs 7 0x7341437575a371a354a1a471a371)) = box27686_9_gram248_run0 := by decide +kernel

private theorem box27686_9_gram248_run : box27686_9_gram242_right.bind (run row27686Orientation.signs 7 0x7341437575a371a354a1a471a371) = box27686_9_gram248_run0 :=
  box27686_9_gram248_run0_eq

def box27686_9_gram248 : Tree 12 := .close 7 0x7341437575a371a354a1a471a371
private theorem box27686_9_gram248_checked : box27686_9_gram248.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram242_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram248_run (by decide +kernel)

def box27686_9_gram242 : Tree 12 := .split 0 0x0 1 10 (158407875732333) box27686_9_gram243 box27686_9_gram248
theorem box27686_9_gram242_checked : box27686_9_gram242.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram241_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram242_run box27686_9_gram242_left_eq box27686_9_gram242_right_eq box27686_9_gram243_checked box27686_9_gram248_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
