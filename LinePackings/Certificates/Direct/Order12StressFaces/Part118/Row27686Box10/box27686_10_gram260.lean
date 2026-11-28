module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box10.Bounds

/-! # Gram checks for row 27686 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_10_gram260_run : box27686_10_gram259_left.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram259_left :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram259_left

private def box27686_10_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram259_left 0 0 1 10 (158432724244985) false).map Grid.toRows)
private def box27686_10_gram260_left : Option (Grid 12) := box27686_10_gram260_leftRows.map Grid.ofRows
private theorem box27686_10_gram260_left_eq : splitChild? row27686Orientation.signs box27686_10_gram259_left 0 0 1 10 (158432724244985) false = box27686_10_gram260_left := by decide +kernel

private def box27686_10_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram259_left 0 0 1 10 (158432724244985) true).map Grid.toRows)
private def box27686_10_gram260_right : Option (Grid 12) := box27686_10_gram260_rightRows.map Grid.ofRows
private theorem box27686_10_gram260_right_eq : splitChild? row27686Orientation.signs box27686_10_gram259_left 0 0 1 10 (158432724244985) true = box27686_10_gram260_right := by decide +kernel

private theorem box27686_10_gram261_run : box27686_10_gram260_left.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram260_left :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram260_left

private def box27686_10_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram260_left 0 0 1 7 (-67757678407302) false).map Grid.toRows)
private def box27686_10_gram261_left : Option (Grid 12) := box27686_10_gram261_leftRows.map Grid.ofRows
private theorem box27686_10_gram261_left_eq : splitChild? row27686Orientation.signs box27686_10_gram260_left 0 0 1 7 (-67757678407302) false = box27686_10_gram261_left := by decide +kernel

private def box27686_10_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram260_left 0 0 1 7 (-67757678407302) true).map Grid.toRows)
private def box27686_10_gram261_right : Option (Grid 12) := box27686_10_gram261_rightRows.map Grid.ofRows
private theorem box27686_10_gram261_right_eq : splitChild? row27686Orientation.signs box27686_10_gram260_left 0 0 1 7 (-67757678407302) true = box27686_10_gram261_right := by decide +kernel

private def box27686_10_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram261_left.bind (run row27686Orientation.signs 12 0x31747143437171434371437554717341437575a154a1a471))).map Grid.toRows)
private def box27686_10_gram262_run0 : Option (Grid 12) := box27686_10_gram262_run0Rows.map Grid.ofRows
private theorem box27686_10_gram262_run0_eq : (box27686_10_gram261_left.bind (run row27686Orientation.signs 12 0x31747143437171434371437554717341437575a154a1a471)) = box27686_10_gram262_run0 := by decide +kernel

private theorem box27686_10_gram262_run : box27686_10_gram261_left.bind (run row27686Orientation.signs 12 0x31747143437171434371437554717341437575a154a1a471) = box27686_10_gram262_run0 :=
  box27686_10_gram262_run0_eq

def box27686_10_gram262 : Tree 12 := .close 12 0x31747143437171434371437554717341437575a154a1a471
private theorem box27686_10_gram262_checked : box27686_10_gram262.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram261_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram262_run (by decide +kernel)

private def box27686_10_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram261_right.bind (run row27686Orientation.signs 5 0x213070323270a4717031))).map Grid.toRows)
private def box27686_10_gram263_run0 : Option (Grid 12) := box27686_10_gram263_run0Rows.map Grid.ofRows
private theorem box27686_10_gram263_run0_eq : (box27686_10_gram261_right.bind (run row27686Orientation.signs 5 0x213070323270a4717031)) = box27686_10_gram263_run0 := by decide +kernel

private theorem box27686_10_gram263_run : box27686_10_gram261_right.bind (run row27686Orientation.signs 5 0x213070323270a4717031) = box27686_10_gram263_run0 :=
  box27686_10_gram263_run0_eq

private def box27686_10_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram263_run0 0 0 3 7 (-58657111847735) false).map Grid.toRows)
private def box27686_10_gram263_left : Option (Grid 12) := box27686_10_gram263_leftRows.map Grid.ofRows
private theorem box27686_10_gram263_left_eq : splitChild? row27686Orientation.signs box27686_10_gram263_run0 0 0 3 7 (-58657111847735) false = box27686_10_gram263_left := by decide +kernel

private def box27686_10_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram263_run0 0 0 3 7 (-58657111847735) true).map Grid.toRows)
private def box27686_10_gram263_right : Option (Grid 12) := box27686_10_gram263_rightRows.map Grid.ofRows
private theorem box27686_10_gram263_right_eq : splitChild? row27686Orientation.signs box27686_10_gram263_run0 0 0 3 7 (-58657111847735) true = box27686_10_gram263_right := by decide +kernel

private def box27686_10_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram263_left.bind (run row27686Orientation.signs 4 0x734143a771a3a371))).map Grid.toRows)
private def box27686_10_gram264_run0 : Option (Grid 12) := box27686_10_gram264_run0Rows.map Grid.ofRows
private theorem box27686_10_gram264_run0_eq : (box27686_10_gram263_left.bind (run row27686Orientation.signs 4 0x734143a771a3a371)) = box27686_10_gram264_run0 := by decide +kernel

private theorem box27686_10_gram264_run : box27686_10_gram263_left.bind (run row27686Orientation.signs 4 0x734143a771a3a371) = box27686_10_gram264_run0 :=
  box27686_10_gram264_run0_eq

def box27686_10_gram264 : Tree 12 := .close 4 0x734143a771a3a371
private theorem box27686_10_gram264_checked : box27686_10_gram264.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram263_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram264_run (by decide +kernel)

private def box27686_10_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram263_right.bind (run row27686Orientation.signs 8 0x10737032327173212130321021733270))).map Grid.toRows)
private def box27686_10_gram265_run0 : Option (Grid 12) := box27686_10_gram265_run0Rows.map Grid.ofRows
private theorem box27686_10_gram265_run0_eq : (box27686_10_gram263_right.bind (run row27686Orientation.signs 8 0x10737032327173212130321021733270)) = box27686_10_gram265_run0 := by decide +kernel

private theorem box27686_10_gram265_run : box27686_10_gram263_right.bind (run row27686Orientation.signs 8 0x10737032327173212130321021733270) = box27686_10_gram265_run0 :=
  box27686_10_gram265_run0_eq

def box27686_10_gram265 : Tree 12 := .close 8 0x10737032327173212130321021733270
private theorem box27686_10_gram265_checked : box27686_10_gram265.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram263_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram265_run (by decide +kernel)

def box27686_10_gram263 : Tree 12 := .split 5 0x213070323270a4717031 3 7 (-58657111847735) box27686_10_gram264 box27686_10_gram265
private theorem box27686_10_gram263_checked : box27686_10_gram263.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram261_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram263_run box27686_10_gram263_left_eq box27686_10_gram263_right_eq box27686_10_gram264_checked box27686_10_gram265_checked

def box27686_10_gram261 : Tree 12 := .split 0 0x0 1 7 (-67757678407302) box27686_10_gram262 box27686_10_gram263
private theorem box27686_10_gram261_checked : box27686_10_gram261.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram260_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram261_run box27686_10_gram261_left_eq box27686_10_gram261_right_eq box27686_10_gram262_checked box27686_10_gram263_checked

private def box27686_10_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram260_right.bind (run row27686Orientation.signs 7 0x7341437575a371a354a1a471a371))).map Grid.toRows)
private def box27686_10_gram266_run0 : Option (Grid 12) := box27686_10_gram266_run0Rows.map Grid.ofRows
private theorem box27686_10_gram266_run0_eq : (box27686_10_gram260_right.bind (run row27686Orientation.signs 7 0x7341437575a371a354a1a471a371)) = box27686_10_gram266_run0 := by decide +kernel

private theorem box27686_10_gram266_run : box27686_10_gram260_right.bind (run row27686Orientation.signs 7 0x7341437575a371a354a1a471a371) = box27686_10_gram266_run0 :=
  box27686_10_gram266_run0_eq

def box27686_10_gram266 : Tree 12 := .close 7 0x7341437575a371a354a1a471a371
private theorem box27686_10_gram266_checked : box27686_10_gram266.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram260_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram266_run (by decide +kernel)

def box27686_10_gram260 : Tree 12 := .split 0 0x0 1 10 (158432724244985) box27686_10_gram261 box27686_10_gram266
theorem box27686_10_gram260_checked : box27686_10_gram260.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram259_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram260_run box27686_10_gram260_left_eq box27686_10_gram260_right_eq box27686_10_gram261_checked box27686_10_gram266_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
