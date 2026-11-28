module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box10.Bounds

/-! # Gram checks for row 29512 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box29512_10_gram50_run : box29512_10_gram49_left.bind (run row29512Orientation.signs 0 0x0) = box29512_10_gram49_left :=
  run_from_zero row29512Orientation.signs 0 box29512_10_gram49_left

private def box29512_10_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram49_left 0 0 4 8 (-93197953583197) false).map Grid.toRows)
private def box29512_10_gram50_left : Option (Grid 12) := box29512_10_gram50_leftRows.map Grid.ofRows
private theorem box29512_10_gram50_left_eq : splitChild? row29512Orientation.signs box29512_10_gram49_left 0 0 4 8 (-93197953583197) false = box29512_10_gram50_left := by decide +kernel

private def box29512_10_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram49_left 0 0 4 8 (-93197953583197) true).map Grid.toRows)
private def box29512_10_gram50_right : Option (Grid 12) := box29512_10_gram50_rightRows.map Grid.ofRows
private theorem box29512_10_gram50_right_eq : splitChild? row29512Orientation.signs box29512_10_gram49_left 0 0 4 8 (-93197953583197) true = box29512_10_gram50_right := by decide +kernel

private theorem box29512_10_gram51_run : box29512_10_gram50_left.bind (run row29512Orientation.signs 0 0x0) = box29512_10_gram50_left :=
  run_from_zero row29512Orientation.signs 0 box29512_10_gram50_left

private def box29512_10_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram50_left 0 0 0 8 (140631616471862) false).map Grid.toRows)
private def box29512_10_gram51_left : Option (Grid 12) := box29512_10_gram51_leftRows.map Grid.ofRows
private theorem box29512_10_gram51_left_eq : splitChild? row29512Orientation.signs box29512_10_gram50_left 0 0 0 8 (140631616471862) false = box29512_10_gram51_left := by decide +kernel

private def box29512_10_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram50_left 0 0 0 8 (140631616471862) true).map Grid.toRows)
private def box29512_10_gram51_right : Option (Grid 12) := box29512_10_gram51_rightRows.map Grid.ofRows
private theorem box29512_10_gram51_right_eq : splitChild? row29512Orientation.signs box29512_10_gram50_left 0 0 0 8 (140631616471862) true = box29512_10_gram51_right := by decide +kernel

private def box29512_10_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram51_left.bind (run row29512Orientation.signs 8 0xa084a0747082a7808740a78487424280))).map Grid.toRows)
private def box29512_10_gram52_run0 : Option (Grid 12) := box29512_10_gram52_run0Rows.map Grid.ofRows
private theorem box29512_10_gram52_run0_eq : (box29512_10_gram51_left.bind (run row29512Orientation.signs 8 0xa084a0747082a7808740a78487424280)) = box29512_10_gram52_run0 := by decide +kernel

private theorem box29512_10_gram52_run : box29512_10_gram51_left.bind (run row29512Orientation.signs 8 0xa084a0747082a7808740a78487424280) = box29512_10_gram52_run0 :=
  box29512_10_gram52_run0_eq

def box29512_10_gram52 : Tree 12 := .close 8 0xa084a0747082a7808740a78487424280
private theorem box29512_10_gram52_checked : box29512_10_gram52.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram51_left = true :=
  Tree.checkToFrom_close_eq box29512_10_gram52_run (by decide +kernel)

private def box29512_10_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram51_right.bind (run row29512Orientation.signs 4 0x8731834081408130))).map Grid.toRows)
private def box29512_10_gram53_run0 : Option (Grid 12) := box29512_10_gram53_run0Rows.map Grid.ofRows
private theorem box29512_10_gram53_run0_eq : (box29512_10_gram51_right.bind (run row29512Orientation.signs 4 0x8731834081408130)) = box29512_10_gram53_run0 := by decide +kernel

private theorem box29512_10_gram53_run : box29512_10_gram51_right.bind (run row29512Orientation.signs 4 0x8731834081408130) = box29512_10_gram53_run0 :=
  box29512_10_gram53_run0_eq

private def box29512_10_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram53_run0 0 0 4 8 (-104663326036355) false).map Grid.toRows)
private def box29512_10_gram53_left : Option (Grid 12) := box29512_10_gram53_leftRows.map Grid.ofRows
private theorem box29512_10_gram53_left_eq : splitChild? row29512Orientation.signs box29512_10_gram53_run0 0 0 4 8 (-104663326036355) false = box29512_10_gram53_left := by decide +kernel

private def box29512_10_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram53_run0 0 0 4 8 (-104663326036355) true).map Grid.toRows)
private def box29512_10_gram53_right : Option (Grid 12) := box29512_10_gram53_rightRows.map Grid.ofRows
private theorem box29512_10_gram53_right_eq : splitChild? row29512Orientation.signs box29512_10_gram53_run0 0 0 4 8 (-104663326036355) true = box29512_10_gram53_right := by decide +kernel

private def box29512_10_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram53_left.bind (run row29512Orientation.signs 7 0x40a880a4a084a041a187a7848740))).map Grid.toRows)
private def box29512_10_gram54_run0 : Option (Grid 12) := box29512_10_gram54_run0Rows.map Grid.ofRows
private theorem box29512_10_gram54_run0_eq : (box29512_10_gram53_left.bind (run row29512Orientation.signs 7 0x40a880a4a084a041a187a7848740)) = box29512_10_gram54_run0 := by decide +kernel

private theorem box29512_10_gram54_run : box29512_10_gram53_left.bind (run row29512Orientation.signs 7 0x40a880a4a084a041a187a7848740) = box29512_10_gram54_run0 :=
  box29512_10_gram54_run0_eq

def box29512_10_gram54 : Tree 12 := .close 7 0x40a880a4a084a041a187a7848740
private theorem box29512_10_gram54_checked : box29512_10_gram54.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram53_left = true :=
  Tree.checkToFrom_close_eq box29512_10_gram54_run (by decide +kernel)

private def box29512_10_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram53_right.bind (run row29512Orientation.signs 12 0x41a8a16581a4a184a1876187a78471848721768087408140))).map Grid.toRows)
private def box29512_10_gram55_run0 : Option (Grid 12) := box29512_10_gram55_run0Rows.map Grid.ofRows
private theorem box29512_10_gram55_run0_eq : (box29512_10_gram53_right.bind (run row29512Orientation.signs 12 0x41a8a16581a4a184a1876187a78471848721768087408140)) = box29512_10_gram55_run0 := by decide +kernel

private theorem box29512_10_gram55_run : box29512_10_gram53_right.bind (run row29512Orientation.signs 12 0x41a8a16581a4a184a1876187a78471848721768087408140) = box29512_10_gram55_run0 :=
  box29512_10_gram55_run0_eq

def box29512_10_gram55 : Tree 12 := .close 12 0x41a8a16581a4a184a1876187a78471848721768087408140
private theorem box29512_10_gram55_checked : box29512_10_gram55.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram53_right = true :=
  Tree.checkToFrom_close_eq box29512_10_gram55_run (by decide +kernel)

def box29512_10_gram53 : Tree 12 := .split 4 0x8731834081408130 4 8 (-104663326036355) box29512_10_gram54 box29512_10_gram55
private theorem box29512_10_gram53_checked : box29512_10_gram53.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram51_right = true :=
  Tree.checkToFrom_split_eq box29512_10_gram53_run box29512_10_gram53_left_eq box29512_10_gram53_right_eq box29512_10_gram54_checked box29512_10_gram55_checked

def box29512_10_gram51 : Tree 12 := .split 0 0x0 0 8 (140631616471862) box29512_10_gram52 box29512_10_gram53
private theorem box29512_10_gram51_checked : box29512_10_gram51.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram50_left = true :=
  Tree.checkToFrom_split_eq box29512_10_gram51_run box29512_10_gram51_left_eq box29512_10_gram51_right_eq box29512_10_gram52_checked box29512_10_gram53_checked

private theorem box29512_10_gram56_run : box29512_10_gram50_right.bind (run row29512Orientation.signs 0 0x0) = box29512_10_gram50_right :=
  run_from_zero row29512Orientation.signs 0 box29512_10_gram50_right

private def box29512_10_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram50_right 0 0 0 8 (140631616471862) false).map Grid.toRows)
private def box29512_10_gram56_left : Option (Grid 12) := box29512_10_gram56_leftRows.map Grid.ofRows
private theorem box29512_10_gram56_left_eq : splitChild? row29512Orientation.signs box29512_10_gram50_right 0 0 0 8 (140631616471862) false = box29512_10_gram56_left := by decide +kernel

private def box29512_10_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_10_gram50_right 0 0 0 8 (140631616471862) true).map Grid.toRows)
private def box29512_10_gram56_right : Option (Grid 12) := box29512_10_gram56_rightRows.map Grid.ofRows
private theorem box29512_10_gram56_right_eq : splitChild? row29512Orientation.signs box29512_10_gram50_right 0 0 0 8 (140631616471862) true = box29512_10_gram56_right := by decide +kernel

private def box29512_10_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram56_left.bind (run row29512Orientation.signs 4 0x8072874087424280))).map Grid.toRows)
private def box29512_10_gram57_run0 : Option (Grid 12) := box29512_10_gram57_run0Rows.map Grid.ofRows
private theorem box29512_10_gram57_run0_eq : (box29512_10_gram56_left.bind (run row29512Orientation.signs 4 0x8072874087424280)) = box29512_10_gram57_run0 := by decide +kernel

private theorem box29512_10_gram57_run : box29512_10_gram56_left.bind (run row29512Orientation.signs 4 0x8072874087424280) = box29512_10_gram57_run0 :=
  box29512_10_gram57_run0_eq

def box29512_10_gram57 : Tree 12 := .close 4 0x8072874087424280
private theorem box29512_10_gram57_checked : box29512_10_gram57.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram56_left = true :=
  Tree.checkToFrom_close_eq box29512_10_gram57_run (by decide +kernel)

private def box29512_10_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_10_gram56_right.bind (run row29512Orientation.signs 20 0x41a881a7a165a740a140a1876187a7847184a0847682a0828740a284873187214280834081408130))).map Grid.toRows)
private def box29512_10_gram58_run0 : Option (Grid 12) := box29512_10_gram58_run0Rows.map Grid.ofRows
private theorem box29512_10_gram58_run0_eq : (box29512_10_gram56_right.bind (run row29512Orientation.signs 20 0x41a881a7a165a740a140a1876187a7847184a0847682a0828740a284873187214280834081408130)) = box29512_10_gram58_run0 := by decide +kernel

private theorem box29512_10_gram58_run : box29512_10_gram56_right.bind (run row29512Orientation.signs 20 0x41a881a7a165a740a140a1876187a7847184a0847682a0828740a284873187214280834081408130) = box29512_10_gram58_run0 :=
  box29512_10_gram58_run0_eq

def box29512_10_gram58 : Tree 12 := .close 20 0x41a881a7a165a740a140a1876187a7847184a0847682a0828740a284873187214280834081408130
private theorem box29512_10_gram58_checked : box29512_10_gram58.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram56_right = true :=
  Tree.checkToFrom_close_eq box29512_10_gram58_run (by decide +kernel)

def box29512_10_gram56 : Tree 12 := .split 0 0x0 0 8 (140631616471862) box29512_10_gram57 box29512_10_gram58
private theorem box29512_10_gram56_checked : box29512_10_gram56.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram50_right = true :=
  Tree.checkToFrom_split_eq box29512_10_gram56_run box29512_10_gram56_left_eq box29512_10_gram56_right_eq box29512_10_gram57_checked box29512_10_gram58_checked

def box29512_10_gram50 : Tree 12 := .split 0 0x0 4 8 (-93197953583197) box29512_10_gram51 box29512_10_gram56
theorem box29512_10_gram50_checked : box29512_10_gram50.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram49_left = true :=
  Tree.checkToFrom_split_eq box29512_10_gram50_run box29512_10_gram50_left_eq box29512_10_gram50_right_eq box29512_10_gram51_checked box29512_10_gram56_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
